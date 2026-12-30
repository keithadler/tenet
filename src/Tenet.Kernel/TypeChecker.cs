using System.Numerics;
using System.Runtime.CompilerServices;

namespace Tenet.Kernel;

internal enum LBool : byte
{
    False,
    True,
    Undef,
}

/// <summary>
/// The type checker: type inference, weak head normalization, and definitional equality, following the algorithm of
/// the Lean 4 kernel (lazy delta reduction guided by reducibility hints, proof irrelevance, eta for functions and
/// structures, K-like reduction, native <c>Nat</c> and <c>String</c> literals). One instance checks one declaration;
/// its caches are private to it.
/// </summary>
public sealed class TypeChecker
{
    /// <summary>Upper bound on the size of a <c>Nat</c> literal the checker will compute, in bytes.</summary>
    public static long NatMaxSizeBytes { get; set; } = 128L * 1024 * 1024;

    /// <summary>
    /// Upper bound on definition unfoldings per checker. Lean bounds kernel work with a heartbeat limit; without a
    /// bound, an unsafe definition such as <c>unsafe def f : Nat := f</c> would make normalization spin forever.
    /// </summary>
    public static long MaxUnfolds { get; set; } = System.Environment.GetEnvironmentVariable("TENET_MAX_UNFOLDS") is string mu && long.TryParse(mu, out long muv) && muv > 0 ? muv : 100_000_000;

    private long _unfolds;

    /// <summary>
    /// Take no accelerated path at all. Set while a primitive's equations or samples are themselves being checked: the
    /// samples are evaluated, and evaluating them by the shortcut would confirm any body whatever.
    /// </summary>
    public bool SkipPrimitives { get; init; }

    /// <summary>
    /// Leave string literals stuck and take no byte array shortcut. Set while the meaning of those literals is itself
    /// being checked under the 4.38 rules: a definition could otherwise be justified by the very literal it is meant to
    /// explain. Arithmetic is not affected, since it is checked on its own.
    /// </summary>
    internal bool ValidatingLiterals { get; init; }

    /// <summary>
    /// Step a well-founded recursion without evaluating its termination proof. Set only while a primitive is evaluated at
    /// sample values; see <see cref="ReplaceAccProof"/>.
    /// </summary>
    internal bool ReplaceAccProofs { get; init; }

    /// <summary>Recursion steps <see cref="ReplaceAccProofs"/> allows one checker. The samples need fewer than a hundred.</summary>
    private const int MaxAccSteps = 10_000;

    private int _accSteps;
    private bool? _accOk;

    public Environment Env { get; }
    public LocalContext Lctx { get; }
    private readonly DefinitionSafety _safety;

    /// <summary>
    /// The trace this checker records into: the one attached to the thread when the checker was created, or null.
    /// While tracing, the inference, normalization and success caches are bypassed, since a cache hit would skip the
    /// steps that justify it. See <see cref="Trace"/>.
    /// </summary>
    private readonly KernelTrace? _trace;

    /// <summary>Process-wide counters of kernel work, for diagnostics and for proving a run was not vacuous.</summary>
    public static class Stats
    {
        /// <summary>Counting is off by default: atomic increments on hot paths serialize parallel checking.</summary>
        public static bool Enabled { get; set; }

        private static long s_infer, s_whnf, s_whnfCore, s_defEq, s_unfold, s_iota, s_natLit, s_faithfulRetries;
        /// <summary>Declarations the fast mode rejected that were then re-checked with the failure cache off.</summary>
        public static long FaithfulRetries => s_faithfulRetries;
        internal static void CountFaithfulRetry() => Count(ref s_faithfulRetries);
        private static long s_unfoldWhnf, s_unfoldLazy, s_whnfCoreHit, s_whnfHit, s_inferHit, s_defEqSuccessHit, s_recTry, s_recOk;
        internal static void Count(ref long c) { if (Enabled) Interlocked.Increment(ref c); }
        public static string Detail => $"unfold in whnf {s_unfoldWhnf}, unfold in lazy delta {s_unfoldLazy}; cache hits: whnfCore {s_whnfCoreHit}, whnf {s_whnfHit}, infer {s_inferHit}, defEq success {s_defEqSuccessHit}; recursor attempts {s_recTry} of which reduced {s_recOk}";
        internal static void UnfoldWhnf() => Count(ref s_unfoldWhnf);
        internal static void UnfoldLazy() => Count(ref s_unfoldLazy);
        internal static void WhnfCoreHit() => Count(ref s_whnfCoreHit);
        internal static void WhnfHit() => Count(ref s_whnfHit);
        internal static void InferHit() => Count(ref s_inferHit);
        internal static void DefEqSuccessHit() => Count(ref s_defEqSuccessHit);
        internal static void RecTry() => Count(ref s_recTry);
        internal static void RecOk() => Count(ref s_recOk);
        public static long Infer => s_infer;
        public static long Whnf => s_whnf;
        public static long WhnfCore => s_whnfCore;
        public static long DefEq => s_defEq;
        public static long Unfold => s_unfold;
        public static long Iota => s_iota;
        public static long NatLit => s_natLit;
        internal static void CountInfer()
        {
            if (Enabled)
            {
                Interlocked.Increment(ref s_infer);
            }
        }
        internal static void CountWhnf()
        {
            if (Enabled)
            {
                Interlocked.Increment(ref s_whnf);
            }
        }
        internal static void CountWhnfCore()
        {
            if (Enabled)
            {
                Interlocked.Increment(ref s_whnfCore);
            }
        }
        internal static void CountDefEq()
        {
            if (Enabled)
            {
                Interlocked.Increment(ref s_defEq);
            }
        }
        internal static void CountUnfold()
        {
            if (Enabled)
            {
                Interlocked.Increment(ref s_unfold);
            }
        }
        internal static void CountIota()
        {
            if (Enabled)
            {
                Interlocked.Increment(ref s_iota);
            }
        }
        internal static void CountNatLit()
        {
            if (Enabled)
            {
                Interlocked.Increment(ref s_natLit);
            }
        }
        public static void Reset()
        {
            s_infer = s_whnf = s_whnfCore = s_defEq = s_unfold = s_iota = s_natLit = s_faithfulRetries = 0;
        }
        public static string Summary => $"infer {Infer}, whnf {Whnf}, whnfCore {WhnfCore}, defEq {DefEq}, unfold {Unfold}, iota {Iota}, natLit {NatLit}, faithful retries {FaithfulRetries}";

        private static readonly System.Collections.Concurrent.ConcurrentDictionary<Name, long> s_unfoldsByName = new();
        internal static void CountUnfold(Name n)
        {
            if (Enabled)
            {
                Interlocked.Increment(ref s_unfold);
                s_unfoldsByName.AddOrUpdate(n, 1, (_, c) => c + 1);
            }
        }

        /// <summary>The most often unfolded definitions, like Lean's `[kernel] unfolded declarations` diagnostics.</summary>
        public static IEnumerable<(Name Name, long Count)> TopUnfolds(int n) =>
            s_unfoldsByName.OrderByDescending(kv => kv.Value).Take(n).Select(kv => (kv.Key, kv.Value));
    }
    private bool _eagerReduce;
    private Name[]? _lparams;

    private readonly Dictionary<Expr, Expr> _inferOnlyCache = new();
    private readonly Dictionary<Expr, Expr> _checkCache = new();
    private readonly Dictionary<Expr, Expr> _whnfCoreCache = new();
    private readonly Dictionary<Expr, Expr> _whnfCache = new();
    private readonly Dictionary<Expr, Expr> _unfoldCache = new();
    private readonly HashSet<(Expr, Expr)> _success = new();
    private readonly HashSet<(Expr, Expr)> _failure = new();

    // Pairs whose comparison ran out of stack while the arguments of two applications of one definition were being
    // compared ahead of unfolding it, and whether such a comparison is under way. See TryArgsBeforeUnfold.
    private HashSet<(Expr, Expr)>? _tooDeep;
    private bool _probingArgs;

    private static readonly Name NatZero = Name.Of("Nat", "zero");
    private static readonly Name NatSucc = Name.Of("Nat", "succ");
    private static readonly Name NatAdd = Name.Of("Nat", "add");
    private static readonly Name NatSub = Name.Of("Nat", "sub");
    private static readonly Name NatMul = Name.Of("Nat", "mul");
    private static readonly Name NatPow = Name.Of("Nat", "pow");
    private static readonly Name NatGcd = Name.Of("Nat", "gcd");
    private static readonly Name NatMod = Name.Of("Nat", "mod");
    private static readonly Name NatDiv = Name.Of("Nat", "div");
    private static readonly Name NatBeq = Name.Of("Nat", "beq");
    private static readonly Name NatBle = Name.Of("Nat", "ble");
    private static readonly Name NatLand = Name.Of("Nat", "land");
    private static readonly Name NatLor = Name.Of("Nat", "lor");
    private static readonly Name NatXor = Name.Of("Nat", "xor");
    private static readonly Name NatShiftLeft = Name.Of("Nat", "shiftLeft");
    private static readonly Name NatShiftRight = Name.Of("Nat", "shiftRight");
    private static readonly Name ByteArraySize = Name.Of("ByteArray", "size");
    private static readonly Name ByteArrayGetAsNat = Name.Of("ByteArray", "getAsNat!");
    private static readonly Name BoolTrue = Name.Of("Bool", "true");
    private static readonly Name BoolFalse = Name.Of("Bool", "false");
    private static readonly Name EagerReduce = Name.Of("eagerReduce");
    private static readonly Name LeanReduceBool = Name.Of("Lean", "reduceBool");
    private static readonly Name LeanReduceNat = Name.Of("Lean", "reduceNat");

    private static readonly Expr NatZeroExpr = Expr.Const(NatZero, []);
    private static readonly Expr BoolTrueExpr = Expr.Const(BoolTrue, []);
    private static readonly Expr BoolFalseExpr = Expr.Const(BoolFalse, []);
    private static readonly Expr DontCare = Expr.Const(Name.Of("dontcare"), []);

    public TypeChecker(Environment env, LocalContext? lctx = null, DefinitionSafety safety = DefinitionSafety.Safe)
    {
        Env = env;
        Lctx = lctx ?? new LocalContext();
        _safety = safety;
        _cacheFailures = CacheFailures && !t_faithful;
        _trace = KernelTrace.Current;
    }

    // ------------------------------------------------------------------ public API

    /// <summary>Infer the type of <paramref name="e"/>, assuming it is well typed.</summary>
    public Expr Infer(Expr e) => InferTypeCore(e, inferOnly: true);

    /// <summary>Type check <paramref name="e"/>, allowing only the universe parameters <paramref name="lparams"/>, and return its type.</summary>
    public Expr Check(Expr e, Name[] lparams)
    {
        Name[]? saved = _lparams;
        _lparams = lparams;
        try
        {
            return InferTypeCore(e, inferOnly: false);
        }
        finally
        {
            _lparams = saved;
        }
    }

    /// <summary>Type check <paramref name="e"/> without restricting universe parameters.</summary>
    public Expr Check(Expr e)
    {
        Name[]? saved = _lparams;
        _lparams = null;
        try
        {
            return InferTypeCore(e, inferOnly: false);
        }
        finally
        {
            _lparams = saved;
        }
    }

    public Expr EnsureSort(Expr e, Expr s) => EnsureSortCore(e, s);
    public Expr EnsureSort(Expr e) => EnsureSortCore(e, e);
    public Expr EnsurePi(Expr e, Expr s) => EnsurePiCore(e, s);
    public Expr EnsurePi(Expr e) => EnsurePiCore(e, e);
    /// <summary>Ensure the type of <paramref name="e"/> is a sort and return that sort.</summary>
    public Expr EnsureType(Expr e) => EnsureSortCore(Infer(e), e);
    public Expr EnsureFun(Expr e) => EnsurePiCore(Infer(e), e);

    /// <summary>True when <paramref name="e"/> is a proposition, that is, its type is <c>Prop</c> up to level normalization.</summary>
    public bool IsProp(Expr e)
    {
        var s = (SortExpr)EnsureSort(Infer(e));
        return s.Level.NormalizesToZero();
    }

    // ------------------------------------------------------------------ inference

    private Expr EnsureSortCore(Expr e, Expr s)
    {
        if (e is SortExpr)
        {
            return e;
        }
        Expr n = Whnf(e);
        if (n is SortExpr)
        {
            return n;
        }
        throw new KernelException($"type expected, but got\n  {s}\nof type\n  {e}");
    }

    private Expr EnsurePiCore(Expr e, Expr s)
    {
        if (e is PiExpr)
        {
            return e;
        }
        Expr n = Whnf(e);
        if (n is PiExpr)
        {
            return n;
        }
        throw new KernelException($"function expected, but got\n  {s}\nof type\n  {e}");
    }

    private void CheckLevel(Level l)
    {
        if (_lparams is not null && l.GetUndefParam(_lparams) is Name n)
        {
            throw new KernelException($"invalid reference to undefined universe level parameter '{n}'");
        }
    }

    private Expr InferFVar(FVarExpr e) => Lctx.Find(e.Id)?.Type ?? throw new KernelException("unknown free variable");

    private Expr InferConstant(ConstExpr e, bool inferOnly)
    {
        ConstantInfo info = Env.Get(e.Name);
        if (info.LevelParams.Length != e.Levels.Length)
        {
            throw new KernelException($"incorrect number of universe levels parameters for '{e.Name}', #{info.LevelParams.Length} expected, #{e.Levels.Length} provided");
        }
        if (!inferOnly)
        {
            if (info.IsUnsafe && _safety != DefinitionSafety.Unsafe)
            {
                throw new KernelException($"invalid declaration, it uses unsafe declaration '{e.Name}'");
            }
            if (info is DefinitionInfo { Safety: DefinitionSafety.Partial } && _safety == DefinitionSafety.Safe)
            {
                throw new KernelException($"invalid declaration, safe declaration must not contain partial declaration '{e.Name}'");
            }
            foreach (Level l in e.Levels)
            {
                CheckLevel(l);
            }
        }
        return info.InstantiateTypeLevelParams(e.Levels);
    }

    private Expr InferLambda(Expr e, bool inferOnly)
    {
        var fvars = new List<Expr>();
        while (e is LamExpr lam)
        {
            Expr d = ExprOps.InstantiateRev(lam.Domain, fvars);
            if (!inferOnly)
            {
                EnsureSortCore(InferTypeCore(d, inferOnly), d);
            }
            fvars.Add(Lctx.MkLocalDecl(lam.BinderName, d, lam.Info));
            e = lam.Body;
        }
        Expr r = InferTypeCore(ExprOps.InstantiateRev(e, fvars), inferOnly);
        r = ExprOps.CheapBetaReduce(r);
        return Lctx.MkPi(fvars, r);
    }

    private Expr InferPi(Expr e, bool inferOnly)
    {
        var fvars = new List<Expr>();
        var us = new List<Level>();
        while (e is PiExpr pi)
        {
            Expr d = ExprOps.InstantiateRev(pi.Domain, fvars);
            var t1 = (SortExpr)EnsureSortCore(InferTypeCore(d, inferOnly), d);
            us.Add(t1.Level);
            fvars.Add(Lctx.MkLocalDecl(pi.BinderName, d, pi.Info));
            e = pi.Body;
        }
        e = ExprOps.InstantiateRev(e, fvars);
        var s = (SortExpr)EnsureSortCore(InferTypeCore(e, inferOnly), e);
        Level r = s.Level;
        for (int i = us.Count - 1; i >= 0; i--)
        {
            r = Level.MkIMax(us[i], r);
        }
        return Expr.Sort(r);
    }

    private static bool IsEagerReduce(Expr e) => e.IsAppOfArity(EagerReduce, 2);

    private Expr InferApp(AppExpr e, bool inferOnly)
    {
        if (!inferOnly)
        {
            var fType = (PiExpr)EnsurePiCore(InferTypeCore(e.Fn, inferOnly), e);
            Expr aType = InferTypeCore(e.Arg, inferOnly);
            Expr dType = fType.Domain;
            if (IsEagerReduce(e.Arg))
            {
                bool saved = _eagerReduce;
                _eagerReduce = true;
                try
                {
                    if (!IsDefEq(aType, dType))
                    {
                        throw AppTypeMismatch(e, fType, aType);
                    }
                }
                finally
                {
                    _eagerReduce = saved;
                }
            }
            else if (!IsDefEq(aType, dType))
            {
                throw AppTypeMismatch(e, fType, aType);
            }
            return ExprOps.Instantiate1(fType.Body, e.Arg);
        }
        else
        {
            Expr f = e.GetAppArgs(out Expr[] args);
            Expr fType = InferTypeCore(f, inferOnly: true);
            int j = 0;
            int nargs = args.Length;
            for (int i = 0; i < nargs; i++)
            {
                if (fType is PiExpr pi)
                {
                    fType = pi.Body;
                }
                else
                {
                    fType = ExprOps.InstantiateRev(fType, args.AsSpan(j, i - j));
                    fType = ((PiExpr)EnsurePiCore(fType, e)).Body;
                    j = i;
                }
            }
            return ExprOps.InstantiateRev(fType, args.AsSpan(j, nargs - j));
        }
    }

    private KernelException AppTypeMismatch(Expr app, PiExpr fType, Expr argType) =>
        new($"application type mismatch in\n  {ExprPrinter.Print(app, Lctx)}\nargument has type\n  {ExprPrinter.Print(argType, Lctx)}\nbut function has type\n  {ExprPrinter.Print(fType, Lctx)}");

    private Expr InferLet(Expr e, bool inferOnly)
    {
        var fvars = new List<Expr>();
        while (e is LetExpr let)
        {
            Expr type = ExprOps.InstantiateRev(let.Type, fvars);
            Expr val = ExprOps.InstantiateRev(let.Value, fvars);
            if (!inferOnly)
            {
                EnsureSortCore(InferTypeCore(type, inferOnly), type);
                Expr valType = InferTypeCore(val, inferOnly);
                if (!IsDefEq(valType, type))
                {
                    throw new KernelException($"type mismatch at let binding '{let.Name}'\n  value has type\n  {ExprPrinter.Print(valType, Lctx)}\nbut is expected to have type\n  {ExprPrinter.Print(type, Lctx)}");
                }
            }
            fvars.Add(Lctx.MkLetDecl(let.Name, type, val));
            e = let.Body;
        }
        Expr r = InferTypeCore(ExprOps.InstantiateRev(e, fvars), inferOnly);
        r = ExprOps.CheapBetaReduce(r);
        return Lctx.MkPi(fvars, r, removeDeadLet: true);
    }

    private Expr InferProj(ProjExpr e, bool inferOnly)
    {
        Expr type = Whnf(InferTypeCore(e.Struct, inferOnly));
        Expr I = type.GetAppArgs(out Expr[] args);
        if (I is not ConstExpr ic || !ic.Name.Equals(e.StructName))
        {
            throw InvalidProj(e);
        }
        if (Env.Get(ic.Name) is not InductiveInfo ival)
        {
            throw InvalidProj(e);
        }
        // Since 4.38 a type says whether it has projections, which its declaration was checked for. One whose fields are
        // not all proofs is then never an (impredicative) proposition, so the restrictions below have nothing to catch.
        bool declared = Env.Flags438;
        if (declared ? !ival.HasProjections || args.Length != ival.NumParams
                     : ival.Ctors.Length != 1 || args.Length != ival.NumParams + ival.NumIndices)
        {
            throw InvalidProj(e);
        }
        ConstantInfo cinfo = Env.Get(ival.Ctors[0]);
        Expr r = cinfo.InstantiateTypeLevelParams(ic.Levels);
        for (int i = 0; i < ival.NumParams; i++)
        {
            r = Whnf(r);
            if (r is not PiExpr pi)
            {
                throw InvalidProj(e);
            }
            r = ExprOps.Instantiate1(pi.Body, args[i]);
        }
        bool isPropType = !declared && IsProp(type);
        for (int i = 0; i < e.Idx; i++)
        {
            r = Whnf(r);
            if (r is not PiExpr pi)
            {
                throw InvalidProj(e);
            }
            if (pi.Body.HasLooseBVars)
            {
                if (isPropType && !IsProp(pi.Domain))
                {
                    throw InvalidProj(e);
                }
                r = ExprOps.Instantiate1(pi.Body, Expr.Proj(ic.Name, i, e.Struct));
            }
            else
            {
                r = pi.Body;
            }
        }
        r = Whnf(r);
        if (r is not PiExpr last)
        {
            throw InvalidProj(e);
        }
        r = last.Domain;
        if (isPropType && !IsProp(r))
        {
            throw InvalidProj(e);
        }
        return r;
    }

    private KernelException InvalidProj(ProjExpr e) => new($"invalid projection\n  {ExprPrinter.Print(e, Lctx)}");

    private static void CheckNatSize(long numBytes)
    {
        if (numBytes > NatMaxSizeBytes)
        {
            throw new KernelException("the kernel refused a `Nat` numeral because its size exceeds the maximum (TypeChecker.NatMaxSizeBytes)");
        }
    }

    /// <summary>
    /// A literal's type is asserted by its representation rather than derived, so the environment has to agree
    /// that the constant it names is the type the literal means. Without this check a numeric literal is a term of
    /// whatever the file calls <c>Nat</c>: declare <c>Nat</c> as a proposition and <c>3</c> becomes a proof of it,
    /// and if that proposition is <c>False</c> the file has proved False with no axioms at all.
    /// </summary>
    private Expr InferLit(LitExpr e)
    {
        if (e.Value is NatLiteral n)
        {
            CheckNatSize(n.Value.GetByteCount());
            if (!Env.PrimitiveOk(Primitive.NatLiteralType))
            {
                throw new KernelException(
                    "a numeric literal needs Nat to be the inductive type it denotes, with constructors "
                  + "Nat.zero and Nat.succ; this environment declares something else under that name");
            }
        }
        else if (e.Value is ByteArrayLiteral)
        {
            if (!SkipPrimitives && !ValidatingLiterals && !Env.PrimitiveOk(Primitive.ByteArrayLiteralType))
            {
                throw new KernelException(
                    "a byte array literal needs ByteArray to be the type it denotes, a structure over an array of UInt8; "
                  + "this environment declares something else under that name");
            }
        }
        else if (Env.Flags438)
        {
            if (!SkipPrimitives && !ValidatingLiterals && !Env.StringLitOk(((StrLiteral)e.Value).Value))
            {
                throw new KernelException(
                    "a string literal needs String to be the type it denotes, the byte arrays String.ofList makes from a "
                  + "list of characters by encoding them in UTF-8; this environment declares something else under that name");
            }
        }
        else if (!SkipPrimitives && !Env.PrimitiveOk(Primitive.StringLiteralType))
        {
            throw new KernelException(
                "a string literal needs String to be the type it denotes, reachable from a list of characters; "
              + "this environment declares something else under that name");
        }
        return e.Value.Type;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private Expr InferTypeCore(Expr e, bool inferOnly)
    {
        if (_trace is null)
        {
            return InferTypeCoreImpl(e, inferOnly);
        }
        TraceKind kind = inferOnly ? TraceKind.Infer : TraceKind.Check;
        if (_trace.TryRecall(Env, kind, e, out Expr? known))
        {
            return known;
        }
        int mark = _trace.Mark();
        Expr r = InferTypeCoreImpl(e, inferOnly);
        _trace.Conclude(kind, e, r, mark);
        _trace.Remember(Env, kind, e);
        return r;
    }

    private Expr InferTypeCoreImpl(Expr e, bool inferOnly)
    {
        if (e.HasLooseBVars)
        {
            // The rule is recorded here, not on the switch's default arm below, because this guard is what
            // actually refuses a loose bound variable. Anything carrying one is stopped by HasLooseBVars
            // before the switch can dispatch on it, which made the counter on that arm unreachable and the
            // coverage table wrong about its own catalog.
            Rules.Hit(Rule.InferBVar);
            throw new KernelException("type checker does not support loose bound variables, replace them with free variables before invoking it");
        }
        StackGuard.Check();
        Dictionary<Expr, Expr> cache = inferOnly ? _inferOnlyCache : _checkCache;
        if (_trace is null && cache.TryGetValue(e, out Expr? cached))
        {
            Stats.InferHit();
            return cached;
        }
        Stats.CountInfer();
        Expr r;
        switch (e)
        {
            case LitExpr lit:
                Rules.Hit(Rule.InferLit);
                r = InferLit(lit);
                break;
            case ProjExpr p:
                Rules.Hit(Rule.InferProj);
                r = InferProj(p, inferOnly);
                break;
            case FVarExpr f:
                Rules.Hit(Rule.InferFVar);
                r = InferFVar(f);
                break;
            case SortExpr s:
                Rules.Hit(Rule.InferSort);
                if (!inferOnly)
                {
                    CheckLevel(s.Level);
                }
                r = Expr.Sort(Level.Succ(s.Level));
                break;
            case ConstExpr c:
                Rules.Hit(Rule.InferConst);
                r = InferConstant(c, inferOnly);
                break;
            case LamExpr:
                Rules.Hit(Rule.InferLam);
                r = InferLambda(e, inferOnly);
                break;
            case PiExpr:
                Rules.Hit(Rule.InferPi);
                r = InferPi(e, inferOnly);
                break;
            case AppExpr a:
                Rules.Hit(Rule.InferApp);
                r = InferApp(a, inferOnly);
                break;
            case LetExpr:
                Rules.Hit(Rule.InferLet);
                r = InferLet(e, inferOnly);
                break;
            default:
                // Unreachable: the HasLooseBVars guard above stops every term a BVarExpr can hide in. Kept as a
                // backstop, without a counter, since a counter here could never fire.
                throw new KernelException("unexpected bound variable");
        }
        cache[e] = r;
        return r;
    }

    // ------------------------------------------------------------------ reduction

    /// <param name="head">
    /// The application's head. WhnfCore already has it: finding it again means walking the spine, and both
    /// of the callees below used to walk it separately. On all of Init this path runs 14 million times and
    /// only 12% of those are a recursor at all, so the work done before that is decided is most of the work.
    /// </param>
    /// <summary>The quotient's reduction applies only to the quotient's own constants, not to others of the same name.</summary>
    private bool IsQuotConstant(Name n, QuotKind kind) => Env.Find(n) is QuotInfo q && q.Kind == kind;

    private Expr? ReduceRecursor(Expr e, Expr head, bool cheapRec, bool cheapProj)
    {
        if (head is not ConstExpr fn)
        {
            return null;
        }
        if (Env.QuotInitialized)
        {
            Expr? q = Quot.TryReduceRec(e, fn, Whnf, IsQuotConstant);
            if (q is not null)
            {
                return q;
            }
        }
        if (ReplaceAccProofs)
        {
            e = ReplaceAccProof(e, fn);
        }
        Expr? red = Inductive.TryReduceRec(Env, e, fn,
            t => cheapRec ? WhnfCore(t, cheapRec, cheapProj) : Whnf(t),
            Infer, IsDefEq, IsProp);
        return red;
    }

    /// <summary>
    /// In <c>Acc.rec m x p</c> with data as its result, replace the proof <c>p : Acc r x</c> by
    /// <c>Acc.intro x (fun y h => p.inv h)</c>, which the recursor's rule accepts. Both are proofs of one proposition, so
    /// they are equal by proof irrelevance and the step is an equation of the theory. Neither Lean nor Tenet takes it
    /// while checking a declaration, since it can go on forever. It is needed here because a definition by well-founded
    /// recursion is otherwise stuck when its termination proof uses an axiom: in Lean 4.22, 4.24 and 4.26 the proofs
    /// under <c>Nat.gcd</c> and <c>Nat.bitwise</c> use <c>propext</c>.
    /// </summary>
    private Expr ReplaceAccProof(Expr e, ConstExpr fn)
    {
        if (!fn.Name.Equals(Name.Of("Acc", "rec")) || fn.Levels.Length != 2 || !fn.Levels[0].IsNotZero())
        {
            return e;
        }
        e.GetAppArgs(out Expr[] args);   // α r motive minor x p, then whatever the result is applied to
        if (args.Length < 6 || (args[5].GetAppFn() is ConstExpr c && c.Name.Equals(Name.Of("Acc", "intro"))))
        {
            return e;
        }
        _accOk ??= CheckAccIntro(Env);
        if (_accOk == false)
        {
            return e;
        }
        if (++_accSteps > MaxAccSteps)
        {
            throw new KernelException($"more than {MaxAccSteps} recursion steps while evaluating a primitive at a sample value");
        }
        args[5] = AccIntro(fn.Levels[1], args[0], args[1], args[4], args[5]);
        return Expr.MkApp(fn, args);
    }

    /// <summary>
    /// <c>Acc.intro x (Acc.rec (motive := fun x _ => ∀ y, r y x → Acc r y) (fun x h _ => h) x p)</c>. The arguments must
    /// have no loose bound variables.
    /// </summary>
    private static Expr AccIntro(Level u, Expr alpha, Expr r, Expr x, Expr p)
    {
        Name n = Name.Of("x");
        Expr acc = Expr.MkApp(Expr.Const(Name.Of("Acc"), [u]), alpha, r);
        // ∀ y, r y (#i) → Acc r y, with i counted outside the binder
        Expr Below(int i) => Expr.Pi(n, alpha, Expr.Pi(n, Expr.MkApp(r, Expr.BVar(0), Expr.BVar(i + 1)), Expr.App(acc, Expr.BVar(1))));
        Expr motive = Expr.Lam(n, alpha, Expr.Lam(n, Expr.App(acc, Expr.BVar(0)), Below(1)));
        Expr ih = Expr.Pi(n, alpha, Expr.Pi(n, Expr.MkApp(r, Expr.BVar(0), Expr.BVar(2)), Below(1)));
        Expr minor = Expr.Lam(n, alpha, Expr.Lam(n, Below(0), Expr.Lam(n, ih, Expr.BVar(1))));
        Expr inv = Expr.MkApp(Expr.Const(Name.Of("Acc", "rec"), [Level.Zero, u]), alpha, r, motive, minor, x, p);
        return Expr.MkApp(Expr.Const(Name.Of("Acc", "intro"), [u]), alpha, r, x, inv);
    }

    /// <summary>
    /// Whether <see cref="AccIntro"/> proves what it replaces, for the file's own <c>Acc</c> and any α, r, x and p: the
    /// term is type checked over variables, so nothing is taken from the names.
    /// </summary>
    private static bool CheckAccIntro(Environment env)
    {
        if (env.Find(Name.Of("Acc", "rec")) is not RecursorInfo { NumParams: 2, NumMotives: 1, NumMinors: 1, NumIndices: 1 })
        {
            return false;
        }
        try
        {
            var tc = new TypeChecker(env) { SkipPrimitives = true };
            Level u = Level.Param(Name.Of("u"));
            Expr alpha = tc.Lctx.MkLocalDecl(Name.Of("α"), Expr.Sort(u));
            Expr r = tc.Lctx.MkLocalDecl(Name.Of("r"), Expr.Arrow(alpha, Expr.Arrow(alpha, Expr.Prop)));
            Expr x = tc.Lctx.MkLocalDecl(Name.Of("x"), alpha);
            Expr prop = Expr.MkApp(Expr.Const(Name.Of("Acc"), [u]), alpha, r, x);
            tc.Check(prop);
            if (!tc.IsProp(prop))
            {
                return false;
            }
            Expr p = tc.Lctx.MkLocalDecl(Name.Of("a"), prop);
            return tc.IsDefEq(tc.Check(AccIntro(u, alpha, r, x, p)), prop);
        }
        catch (KernelException)
        {
            return false;
        }
    }

    private Expr WhnfFVar(FVarExpr e, bool cheapRec, bool cheapProj)
    {
        LocalDecl? d = Lctx.Find(e.Id);
        if (d?.Value is Expr v)
        {
            Rules.Hit(Rule.ZetaFVar);
            _trace?.Step(Rule.ZetaFVar, e, v);
            return WhnfCore(v, cheapRec, cheapProj);
        }
        return e;
    }

    private Expr? ReduceProjCore(Expr c, Name sname, int idx)
    {
        if (Env.Flags438 && c is LitExpr { Value: StrLiteral or ByteArrayLiteral } lit)
        {
            if (ValidatingLiterals && lit.Value is StrLiteral)
            {
                return null;
            }
            Expr? field = Inductive.ProjectLiteral(lit, sname, idx);
            if (field is not null)
            {
                Rules.Hit(Rule.LitProj);
                _trace?.Step(Rule.LitProj, Expr.Proj(sname, idx, c), field);
            }
            return field;
        }
        if (c.IsStrLit)
        {
            Rules.Hit(Rule.StringLitToCtor);
            Expr ctorForm = Inductive.StringLitToConstructor(Env, c);
            _trace?.Step(Rule.StringLitToCtor, c, ctorForm);
            c = Whnf(ctorForm);
        }
        Expr mk = c.GetAppArgs(out Expr[] args);
        if (mk is not ConstExpr mkc || Env.Get(mkc.Name) is not ConstructorInfo mkVal)   // `get`, as in Lean's reduce_proj_core
        {
            return null;
        }
        if (!mkVal.Induct.Equals(sname))
        {
            return null;
        }
        int nparams = mkVal.NumParams;
        return nparams + idx < args.Length ? args[nparams + idx] : null;
    }

    private Expr? ReduceProj(ProjExpr e, bool cheapRec, bool cheapProj)
    {
        Expr c = cheapProj ? WhnfCore(e.Struct, cheapRec, cheapProj) : Whnf(e.Struct);
        return ReduceProjCore(c, e.StructName, e.Idx);
    }

    private bool IsLetFVar(Expr e) => e is FVarExpr f && Lctx.Find(f.Id)?.Value is not null;

    /// <summary>Weak head normal form without delta reduction (beta, zeta, projection, iota, quotient).</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public Expr WhnfCore(Expr e, bool cheapRec = false, bool cheapProj = false)
    {
        if (_trace is null)
        {
            return WhnfCoreImpl(e, cheapRec, cheapProj);
        }
        // Only the full reduction is remembered, as only it is cached when not tracing.
        bool remember = !cheapRec && !cheapProj;
        if (remember && _trace.TryRecall(Env, TraceKind.WhnfCore, e, out Expr? known))
        {
            return known;
        }
        int mark = _trace.Mark();
        Expr r = WhnfCoreImpl(e, cheapRec, cheapProj);
        ConcludeReduction(TraceKind.WhnfCore, e, r, mark, remember);
        return r;
    }

    /// <summary>Record e ↝* r over the steps since mark, or drop those steps when nothing changed.</summary>
    private void ConcludeReduction(TraceKind kind, Expr e, Expr r, int mark, bool remember = true)
    {
        if (ReferenceEquals(r, e) || r.Equals(e))
        {
            _trace!.Rollback(mark);
            if (remember)
            {
                _trace.RememberNormal(Env, kind, e);
            }
        }
        else
        {
            _trace!.Conclude(kind, e, r, mark);
            if (remember)
            {
                _trace.Remember(Env, kind, e);
            }
        }
    }

    private Expr WhnfCoreImpl(Expr e, bool cheapRec, bool cheapProj)
    {
        switch (e.Kind)
        {
            case ExprKind.BVar:
            case ExprKind.Sort:
            case ExprKind.Pi:
            case ExprKind.Const:
            case ExprKind.Lam:
            case ExprKind.Lit:
                return e;
            case ExprKind.FVar:
                if (!IsLetFVar(e))
                {
                    return e;
                }
                break;
        }
        if (_trace is null && _whnfCoreCache.TryGetValue(e, out Expr? cached))
        {
            Stats.WhnfCoreHit();
            return cached;
        }
        StackGuard.Check();
        Stats.CountWhnfCore();
        Expr r;
        switch (e)
        {
            case FVarExpr f:
                return WhnfFVar(f, cheapRec, cheapProj);
            case ProjExpr p:
                {
                    Expr? m = ReduceProj(p, cheapRec, cheapProj);
                    if (m is not null) { Rules.Hit(Rule.Proj); _trace?.Step(Rule.Proj, e, m); }
                    r = m is not null ? WhnfCore(m, cheapRec, cheapProj) : e;
                    break;
                }
            case AppExpr:
                {
                    Expr f0 = e.GetAppRevArgs(out Expr[] revArgs);
                    Expr f = WhnfCore(f0, cheapRec, cheapProj);
                    if (f is LamExpr)
                    {
                        int m = 1;
                        int numArgs = revArgs.Length;
                        Expr body = ((LamExpr)f).Body;
                        while (body is LamExpr inner && m < numArgs)
                        {
                            body = inner.Body;
                            m++;
                        }
                        Rules.Hit(Rule.Beta);
                        Expr inst = ExprOps.Instantiate(body, 0, revArgs.AsSpan(numArgs - m, m).ToArray());
                        Expr reduct = Expr.MkRevApp(inst, revArgs.AsSpan(0, numArgs - m));
                        // The head was normalized first (a WhnfCore conclusion just above, when it changed), so the
                        // beta step is taken on the application with the normalized head.
                        _trace?.Step(Rule.Beta, Expr.MkRevApp(f, revArgs), reduct);
                        r = WhnfCore(reduct, cheapRec, cheapProj);
                    }
                    else if (f.Equals(f0))
                    {
                        // Structural, as in the reference (`f == f0`): a cache hit may hand back an equal but distinct object.
                        Stats.RecTry();
                        Expr? red = ReduceRecursor(e, f, cheapRec, cheapProj);
                        if (red is not null)
                        {
                            Stats.RecOk();
                            Stats.CountIota();
                            return WhnfCore(red, cheapRec, cheapProj);
                        }
                        return e;
                    }
                    else
                    {
                        r = WhnfCore(Expr.MkRevApp(f, revArgs), cheapRec, cheapProj);
                    }
                    break;
                }
            case LetExpr let:
                Rules.Hit(Rule.Zeta);
                Expr zeta = ExprOps.Instantiate1(let.Body, let.Value);
                _trace?.Step(Rule.Zeta, e, zeta);
                r = WhnfCore(zeta, cheapRec, cheapProj);
                break;
            default:
                throw new InvalidOperationException();
        }
        if (!cheapRec && !cheapProj && _trace is null)
        {
            _whnfCoreCache[e] = r;
        }
        return r;
    }

    /// <summary>The definition to unfold if the head of <paramref name="e"/> is a delta-reducible constant.</summary>
    private ConstantInfo? IsDelta(Expr e)
    {
        if (e.GetAppFn() is ConstExpr c && Env.Find(c.Name) is ConstantInfo info && info.HasValue && c.Levels.Length == info.LevelParams.Length)
        {
            return info;
        }
        return null;
    }

    private Expr? UnfoldDefinitionCore(Expr e)
    {
        if (e is ConstExpr c && IsDelta(e) is ConstantInfo d)
        {
            if (c.Levels.Length > 0)
            {
                if (_unfoldCache.TryGetValue(e, out Expr? hit))
                {
                    return hit;
                }
                Expr result = d.InstantiateValueLevelParams(c.Levels);
                _unfoldCache[e] = result;
                return result;
            }
            return d.InstantiateValueLevelParams(c.Levels);
        }
        return null;
    }

    /// <summary>Unfold the head constant of <paramref name="e"/>, if it is a definition or theorem.</summary>
    public Expr? UnfoldDefinition(Expr e)
    {
        if (e is AppExpr)
        {
            Expr f0 = e.GetAppRevArgs(out Expr[] revArgs);
            Expr? f = UnfoldDefinitionCore(f0);
            return f is not null ? Expr.MkRevApp(f, revArgs) : null;
        }
        return UnfoldDefinitionCore(e);
    }

    private Expr? ReduceNative(Expr e)
    {
        if (Env.NativeReductionRemoved)
        {
            return null;
        }
        if (e is AppExpr a && a.Arg is ConstExpr && a.Fn is ConstExpr f && (f.Name.Equals(LeanReduceBool) || f.Name.Equals(LeanReduceNat)))
        {
            Rules.Hit(Rule.NativeReduce);
            throw new UnsupportedException($"'{f.Name}' requires running compiled code, which an external checker cannot trust; the declaration cannot be checked");
        }
        return null;
    }

    private static bool IsNatLitExt(Expr e) => e.Equals(NatZeroExpr) || e.IsNatLit;

    private static BigInteger GetNatVal(Expr e) => e is LitExpr { Value: NatLiteral n } ? n.Value : BigInteger.Zero;

    private Expr? ReduceBinNatOp(Func<BigInteger, BigInteger, BigInteger> f, AppExpr e, bool checkSize = false)
    {
        Expr arg1 = Whnf(((AppExpr)e.Fn).Arg);
        if (!IsNatLitExt(arg1))
        {
            return null;
        }
        Expr arg2 = Whnf(e.Arg);
        if (!IsNatLitExt(arg2))
        {
            return null;
        }
        BigInteger r = f(GetNatVal(arg1), GetNatVal(arg2));
        if (checkSize)
        {
            CheckNatSize(r.GetByteCount());
        }
        Rules.Hit(Rule.NatLitOp);
        return Expr.NatLit(r);
    }

    private Expr? ReduceBinNatPred(Func<BigInteger, BigInteger, bool> f, AppExpr e)
    {
        Expr arg1 = Whnf(((AppExpr)e.Fn).Arg);
        if (!IsNatLitExt(arg1))
        {
            return null;
        }
        Expr arg2 = Whnf(e.Arg);
        if (!IsNatLitExt(arg2))
        {
            return null;
        }
        Rules.Hit(Rule.NatLitPred);
        return f(GetNatVal(arg1), GetNatVal(arg2)) ? BoolTrueExpr : BoolFalseExpr;
    }

    private static int GetCountArg(BigInteger count, string op)
    {
        if (count > uint.MaxValue)
        {
            throw new KernelException($"the kernel refused to evaluate `{op}` because its second argument does not fit in a 32-bit unsigned integer");
        }
        return (int)Math.Min((long)count, int.MaxValue);
    }

    private Expr? ReducePow(AppExpr e)
    {
        Expr arg1 = Whnf(((AppExpr)e.Fn).Arg);
        if (!IsNatLitExt(arg1))
        {
            return null;
        }
        Expr arg2 = Whnf(e.Arg);
        if (!IsNatLitExt(arg2))
        {
            return null;
        }
        BigInteger b = GetNatVal(arg1);
        BigInteger ex = GetNatVal(arg2);
        int k = GetCountArg(ex, "Nat.pow");
        if (b > 1 && k != 0 && b.GetByteCount() > NatMaxSizeBytes / k)
        {
            throw new KernelException("the kernel refused to evaluate `Nat.pow` because the result would exceed the maximum numeral size");
        }
        return Expr.NatLit(BigInteger.Pow(b, k));
    }

    private Expr? ReduceShiftLeft(AppExpr e)
    {
        Expr arg1 = Whnf(((AppExpr)e.Fn).Arg);
        if (!IsNatLitExt(arg1))
        {
            return null;
        }
        Expr arg2 = Whnf(e.Arg);
        if (!IsNatLitExt(arg2))
        {
            return null;
        }
        BigInteger v = GetNatVal(arg1);
        BigInteger shift = GetNatVal(arg2);
        if (v.IsZero)
        {
            return Expr.NatLit(BigInteger.Zero);
        }
        int k = GetCountArg(shift, "Nat.shiftLeft");
        CheckNatSize(v.GetByteCount() + k / 8 + 1);
        return Expr.NatLit(v << k);
    }

    /// <summary>
    /// Whether the constant behind an accelerated path is the primitive it is named after. See <see cref="Primitives"/>:
    /// dispatching on the name alone lets an export declare <c>Nat.add</c> as something else and have the kernel
    /// compute addition anyway.
    /// </summary>
    private bool Shortcut(Primitive p) => !SkipPrimitives && Env.PrimitiveOk(p);

    private bool LitShortcut(Primitive p) => !ValidatingLiterals && Shortcut(p);

    /// <summary><c>ByteArray.getAsNat! b i</c> on literals: the byte at <c>i</c>, or 0 past the end (lean4#16917).</summary>
    private Expr? ReduceByteArrayGet(AppExpr e)
    {
        if (Whnf(((AppExpr)e.Fn).Arg) is not LitExpr { Value: ByteArrayLiteral bytes })
        {
            return null;
        }
        Expr index = Whnf(e.Arg);
        if (!IsNatLitExt(index))
        {
            return null;
        }
        BigInteger i = GetNatVal(index);
        Rules.Hit(Rule.ByteArrayOp);
        return Expr.NatLit(i < bytes.Value.Length ? bytes.Value[(int)i] : 0);
    }

    private Expr? ReduceNat(Expr e)
    {
        int nargs = e.GetAppNumArgs();
        if (nargs == 1)
        {
            var a = (AppExpr)e;
            if (a.Fn.IsConstOf(NatSucc) && a.Fn is ConstExpr { Levels.Length: 0 } && Shortcut(Primitive.NatSucc))
            {
                Expr arg = Whnf(a.Arg);
                if (!IsNatLitExt(arg))
                {
                    return null;
                }
                BigInteger v = GetNatVal(arg) + 1;
                CheckNatSize(v.GetByteCount());
                return Expr.NatLit(v);
            }
            if (Env.Flags438 && a.Fn.IsConstOf(ByteArraySize) && a.Fn is ConstExpr { Levels.Length: 0 } && LitShortcut(Primitive.ByteArraySize)
                && Whnf(a.Arg) is LitExpr { Value: ByteArrayLiteral bytes })
            {
                Rules.Hit(Rule.ByteArrayOp);
                return Expr.NatLit(bytes.Value.Length);
            }
        }
        else if (nargs == 2)
        {
            var a = (AppExpr)e;
            if (((AppExpr)a.Fn).Fn is not ConstExpr f || f.Levels.Length != 0)
            {
                return null;
            }
            Name n = f.Name;
            if (n.Equals(NatAdd) && Shortcut(Primitive.NatAdd))
            {
                return ReduceBinNatOp((x, y) => x + y, a, checkSize: true);
            }
            if (n.Equals(NatSub) && Shortcut(Primitive.NatSub))
            {
                return ReduceBinNatOp((x, y) => x >= y ? x - y : BigInteger.Zero, a, checkSize: true);
            }
            if (n.Equals(NatMul) && Shortcut(Primitive.NatMul))
            {
                return ReduceBinNatOp((x, y) => x * y, a, checkSize: true);
            }
            if (n.Equals(NatPow) && Shortcut(Primitive.NatPow))
            {
                return ReducePow(a);
            }
            if (n.Equals(NatGcd) && Shortcut(Primitive.NatGcd))
            {
                return ReduceBinNatOp(BigInteger.GreatestCommonDivisor, a);
            }
            if (n.Equals(NatMod) && Shortcut(Primitive.NatMod))
            {
                return ReduceBinNatOp((x, y) => y.IsZero ? x : x % y, a);
            }
            if (n.Equals(NatDiv) && Shortcut(Primitive.NatDiv))
            {
                return ReduceBinNatOp((x, y) => y.IsZero ? BigInteger.Zero : x / y, a);
            }
            if (n.Equals(NatBeq) && Shortcut(Primitive.NatBeq))
            {
                return ReduceBinNatPred((x, y) => x == y, a);
            }
            if (n.Equals(NatBle) && Shortcut(Primitive.NatBle))
            {
                return ReduceBinNatPred((x, y) => x <= y, a);
            }
            if (n.Equals(NatLand) && Shortcut(Primitive.NatLand))
            {
                return ReduceBinNatOp((x, y) => x & y, a);
            }
            if (n.Equals(NatLor) && Shortcut(Primitive.NatLor))
            {
                return ReduceBinNatOp((x, y) => x | y, a);
            }
            if (n.Equals(NatXor) && Shortcut(Primitive.NatXor))
            {
                return ReduceBinNatOp((x, y) => x ^ y, a);
            }
            if (n.Equals(NatShiftLeft) && Shortcut(Primitive.NatShiftLeft))
            {
                return ReduceShiftLeft(a);
            }
            if (n.Equals(NatShiftRight) && Shortcut(Primitive.NatShiftRight))
            {
                return ReduceBinNatOp((x, y) => y > int.MaxValue ? BigInteger.Zero : x >> (int)y, a);
            }
            if (Env.Flags438 && n.Equals(ByteArrayGetAsNat) && LitShortcut(Primitive.ByteArrayGetAsNat))
            {
                return ReduceByteArrayGet(a);
            }
        }
        return null;
    }

    /// <summary>Weak head normal form, including delta reduction and literal arithmetic.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public Expr Whnf(Expr e)
    {
        if (_trace is null)
        {
            return WhnfImpl(e);
        }
        if (_trace.TryRecall(Env, TraceKind.Whnf, e, out Expr? known))
        {
            return known;
        }
        int mark = _trace.Mark();
        Expr r = WhnfImpl(e);
        ConcludeReduction(TraceKind.Whnf, e, r, mark);
        return r;
    }

    private Expr WhnfImpl(Expr e)
    {
        switch (e.Kind)
        {
            case ExprKind.BVar:
            case ExprKind.Sort:
            case ExprKind.Pi:
            case ExprKind.Lit:
                return e;
            case ExprKind.FVar:
                if (!IsLetFVar(e))
                {
                    return e;
                }
                break;
        }
        if (_trace is null && _whnfCache.TryGetValue(e, out Expr? cached))
        {
            Stats.WhnfHit();
            return cached;
        }
        Stats.CountWhnf();
        Expr t = e;
        while (true)
        {
            Expr t1 = WhnfCore(t);
            Expr? v = ReduceNative(t1);
            if (v is not null)
            {
                _whnfCache[e] = v;
                return v;
            }
            v = ReduceNat(t1);
            if (v is not null)
            {
                Stats.CountNatLit();
                Rules.Hit(Rule.NatLitOp);
                TraceNatLit(t1, v);
                _whnfCache[e] = v;
                return v;
            }
            Expr? next = UnfoldDefinition(t1);
            if (next is not null)
            {
                Rules.Hit(Rule.Delta);
                _trace?.Step(Rule.Delta, t1, next);
                if (Stats.Enabled)
                {
                    Stats.CountUnfold(((ConstExpr)t1.GetAppFn()).Name);
                    Stats.UnfoldWhnf();
                }
                if (++_unfolds > MaxUnfolds)
                {
                    throw new DeterministicTimeoutException(MaxUnfolds);
                }
                t = next;
            }
            else
            {
                _whnfCache[e] = t1;
                return t1;
            }
        }
    }

    // ------------------------------------------------------------------ definitional equality

    private bool IsDefEqBinding(BindingExpr t, BindingExpr s)
    {
        ExprKind k = t.Kind;
        var subst = new List<Expr>();
        Expr tt = t;
        Expr ss = s;
        do
        {
            var tb = (BindingExpr)tt;
            var sb = (BindingExpr)ss;
            Expr? varSType = null;
            if (!tb.Domain.Equals(sb.Domain))
            {
                varSType = ExprOps.InstantiateRev(sb.Domain, subst);
                Expr varTType = ExprOps.InstantiateRev(tb.Domain, subst);
                if (!IsDefEq(varTType, varSType))
                {
                    return false;
                }
            }
            if (tb.Body.HasLooseBVars || sb.Body.HasLooseBVars)
            {
                varSType ??= ExprOps.InstantiateRev(sb.Domain, subst);
                subst.Add(Lctx.MkLocalDecl(sb.BinderName, varSType, sb.Info));
            }
            else
            {
                subst.Add(DontCare);
            }
            tt = tb.Body;
            ss = sb.Body;
        }
        while (tt.Kind == k && ss.Kind == k);
        return IsDefEq(ExprOps.InstantiateRev(tt, subst), ExprOps.InstantiateRev(ss, subst));
    }

    /// <summary>Level equality, which Lean has decided completely since 4.38 and by normalizing once before that.</summary>
    private bool IsDefEqLevel(Level a, Level b) => Env.Flags438 ? Level.IsEquivComplete(a, b) : Level.IsEquiv(a, b);

    private bool IsDefEqLevels(Level[] a, Level[] b)
    {
        if (a.Length != b.Length)
        {
            return false;
        }
        for (int i = 0; i < a.Length; i++)
        {
            if (!IsDefEqLevel(a[i], b[i]))
            {
                return false;
            }
        }
        return true;
    }

    private LBool QuickIsDefEq(Expr t, Expr s)
    {
        if (t.Equals(s))
        {
            Rules.Hit(Rule.DefEqSyntactic);
            _trace?.Step(Rule.DefEqSyntactic, t, s);
            return LBool.True;
        }
        if (_trace is null && SucceededBefore(t, s))
        {
            Stats.DefEqSuccessHit();
            return LBool.True;
        }
        if (t.Kind == s.Kind)
        {
            switch (t)
            {
                case BindingExpr tb:
                    {
                        Rules.Hit(Rule.DefEqBinding);
                        int mark = _trace?.Mark() ?? 0;
                        bool ok = IsDefEqBinding(tb, (BindingExpr)s);
                        if (_trace is not null)
                        {
                            if (ok) { _trace.Step(Rule.DefEqBinding, t, s, mark); } else { _trace.Rollback(mark); }
                        }
                        return ToLBool(ok);
                    }
                case SortExpr ts:
                    {
                        Rules.Hit(Rule.DefEqSort);
                        bool ok = IsDefEqLevel(ts.Level, ((SortExpr)s).Level);
                        if (ok) { _trace?.Step(Rule.DefEqSort, t, s); }
                        return ToLBool(ok);
                    }
                case LitExpr tl:
                    return ToLBool(tl.Value.Equals(((LitExpr)s).Value));
            }
        }
        return LBool.Undef;
    }

    private static LBool ToLBool(bool b) => b ? LBool.True : LBool.False;

    /// <summary>
    /// The shortcut lazy delta takes for <c>f a =?= f b</c>: equal arguments settle it without unfolding <c>f</c>.
    /// It is only a shortcut, and unfolding both sides is always a complete way on, so when the comparison of the
    /// arguments runs out of stack the answer is "not known" (null) rather than a failed declaration. That happens
    /// with arguments that differ only a million constructors down under a definition that throws them away.
    /// The pairs that could not be compared are remembered, so the next definition in such a chain does not walk
    /// the same depth again. Only the outermost such comparison recovers: one started deep in the stack has little
    /// room left to unfold in.
    /// </summary>
    private bool? TryArgsBeforeUnfold(Expr tn, Expr sn)
    {
        if (!IsDefEqLevels(((ConstExpr)tn.GetAppFn()).Levels, ((ConstExpr)sn.GetAppFn()).Levels))
        {
            return false;
        }
        if (_probingArgs)
        {
            return IsDefEqArgs(tn, sn);
        }
        int mark = _trace?.Mark() ?? 0;
        _probingArgs = true;
        try
        {
            return IsDefEqArgs(tn, sn);
        }
        catch (RecursionLimitException)
        {
            _trace?.Rollback(mark);
            _tooDeep ??= new HashSet<(Expr, Expr)>();
            Expr t = tn;
            Expr s = sn;
            while (t is AppExpr ta && s is AppExpr sa)
            {
                _tooDeep.Add(OrderPair(ta.Arg, sa.Arg));
                t = ta.Fn;
                s = sa.Fn;
            }
            return null;
        }
        finally
        {
            _probingArgs = false;
        }
    }

    private bool IsDefEqArgs(Expr t, Expr s)
    {
        while (t is AppExpr ta && s is AppExpr sa)
        {
            if (!IsDefEq(ta.Arg, sa.Arg))
            {
                return false;
            }
            t = ta.Fn;
            s = sa.Fn;
        }
        return t is not AppExpr && s is not AppExpr;
    }

    /// <summary>Try to solve <c>(fun x, B) =?= s</c> by eta-expanding <paramref name="s"/>.</summary>
    private bool TryEtaExpansionCore(Expr t, Expr s)
    {
        if (t is LamExpr && s is not LamExpr)
        {
            Expr sType = Whnf(Infer(s));
            if (sType is not PiExpr pi)
            {
                return false;
            }
            Expr newS = Expr.Lam(pi.BinderName, pi.Domain, Expr.App(s, Expr.BVar(0)), pi.Info);
            return IsDefEq(t, newS);
        }
        if (Env.Flags438 && EtaExpandRecursor(s) is Expr reduced)
        {
            Rules.Hit(Rule.DefEqEtaRec);
            return IsDefEq(t, reduced);
        }
        return false;
    }

    /// <summary>
    /// A recursor still missing its major premise is a function, and for a type with rule K or eta it computes on a
    /// variable. Apply it to variables for the missing arguments, reduce, and close the result again (lean4#15374).
    /// </summary>
    private Expr? EtaExpandRecursor(Expr s)
    {
        if (s.GetAppFn() is not ConstExpr fn || Env.Get(fn.Name) is not RecursorInfo rec)
        {
            return null;
        }
        int given = s.GetAppNumArgs();
        if (given > rec.MajorIdx || (!rec.K && !Inductive.HasEta(Env, rec.GetMajorInduct())))
        {
            return null;
        }
        Expr type = Whnf(Infer(s));
        Expr app = s;
        var xs = new List<Expr>();
        for (int i = given; i <= rec.MajorIdx; i++)
        {
            if (type is not PiExpr pi)
            {
                return null;
            }
            Expr x = Lctx.MkLocalDecl(pi.BinderName, pi.Domain, pi.Info);
            xs.Add(x);
            app = Expr.App(app, x);
            type = Whnf(ExprOps.Instantiate1(pi.Body, x));
        }
        Expr? r = ReduceRecursor(app, fn, cheapRec: false, cheapProj: false);
        if (r is null)
        {
            return null;
        }
        r = Lctx.MkLambda(xs, r);
        _trace?.Step(Rule.DefEqEtaRec, s, r);
        return r;
    }

    private bool TryEtaExpansion(Expr t, Expr s) => TryEtaExpansionCore(t, s) || TryEtaExpansionCore(s, t);

    /// <summary>Check whether <paramref name="s"/> is <c>mk t.1 ... t.n</c> for a structure constructor <c>mk</c>.</summary>
    private bool TryEtaStructCore(Expr t, Expr s)
    {
        // Lean fetches the head with `env().get`, which throws for an unknown constant; `Find` would turn that
        // rejection into a quiet "no eta" and let the comparison go on to succeed by another route.
        if (s.GetAppFn() is not ConstExpr f || Env.Get(f.Name) is not ConstructorInfo fVal)
        {
            return false;
        }
        int numCtorArgs = fVal.NumParams + fVal.NumFields;
        int given = s.GetAppNumArgs();
        if (Env.Eta437 ? given > numCtorArgs : given != numCtorArgs)
        {
            return false;
        }
        if (!Inductive.HasEta(Env, fVal.Induct))
        {
            return false;
        }
        Expr tType = Infer(t);
        Expr sType = Infer(s);
        if (!IsDefEq(tType, sType))
        {
            return false;
        }
        if (given < numCtorArgs)
        {
            // Lean 4.37 (lean4#15373): a partially applied constructor is a function, so compare both sides applied to
            // fresh variables for the missing fields. The type of a constructor application is a Pi telescope as
            // written, so no normalization is needed to walk it.
            while (sType is PiExpr pi)
            {
                Expr x = Lctx.MkLocalDecl(pi.BinderName, pi.Domain, pi.Info);
                t = Expr.App(t, x);
                s = Expr.App(s, x);
                sType = ExprOps.Instantiate1(pi.Body, x);
            }
            if (s.GetAppNumArgs() != numCtorArgs)
            {
                return false;
            }
        }
        s.GetAppArgs(out Expr[] sArgs);
        for (int i = fVal.NumParams; i < sArgs.Length; i++)
        {
            Expr proj = Expr.Proj(fVal.Induct, i - fVal.NumParams, t);
            if (!IsDefEq(proj, sArgs[i]))
            {
                return false;
            }
        }
        return true;
    }

    private bool TryEtaStruct(Expr t, Expr s) => TryEtaStructCore(t, s) || TryEtaStructCore(s, t);

    private bool IsDefEqApp(Expr t, Expr s)
    {
        if (t is AppExpr && s is AppExpr)
        {
            Expr tFn = t.GetAppArgs(out Expr[] tArgs);
            Expr sFn = s.GetAppArgs(out Expr[] sArgs);
            if (tArgs.Length == sArgs.Length && IsDefEq(tFn, sFn))
            {
                for (int i = 0; i < tArgs.Length; i++)
                {
                    if (!IsDefEq(tArgs[i], sArgs[i]))
                    {
                        return false;
                    }
                }
                return true;
            }
        }
        return false;
    }

    private LBool IsDefEqProofIrrel(Expr t, Expr s)
    {
        Expr tType = Infer(t);
        if (!IsProp(tType))
        {
            return LBool.Undef;
        }
        Expr sType = Infer(s);
        return ToLBool(IsDefEq(tType, sType));
    }

    private static (Expr, Expr) OrderPair(Expr t, Expr s) => t.Hash <= s.Hash ? (t, s) : (s, t);

    private bool FailedBefore(Expr t, Expr s) =>
        t.Hash == s.Hash ? _failure.Contains((t, s)) || _failure.Contains((s, t)) : _failure.Contains(OrderPair(t, s));

    private void CacheFailure(Expr t, Expr s) => _failure.Add(OrderPair(t, s));

    private bool SucceededBefore(Expr t, Expr s) =>
        t.Hash == s.Hash ? _success.Contains((t, s)) || _success.Contains((s, t)) : _success.Contains(OrderPair(t, s));

    private void CacheSuccess(Expr t, Expr s) => _success.Add(OrderPair(t, s));

    /// <summary>If <paramref name="e"/> is <c>s.i ...</c> and can be reduced by <c>whnf_core</c>, return the reduct.</summary>
    private Expr? TryUnfoldProjApp(Expr e)
    {
        if (e.GetAppFn() is ProjExpr)
        {
            Expr n = WhnfCore(e);
            if (n.Equals(e))
            {
                return null;
            }
            Rules.Hit(Rule.UnfoldProjApp);
            _trace?.Step(Rule.UnfoldProjApp, e, n);
            return n;
        }
        return null;
    }

    private enum ReductionStatus : byte
    {
        Continue,
        DefUnknown,
        DefEqual,
        DefDiff,
    }

    private ReductionStatus LazyDeltaReductionStep(ref Expr tn, ref Expr sn)
    {
        Stats.UnfoldLazy();
        Rules.Hit(Rule.DeltaLazy);
        if (++_unfolds > MaxUnfolds)
        {
            throw new DeterministicTimeoutException(MaxUnfolds);
        }
        ConstantInfo? dt = IsDelta(tn);
        ConstantInfo? ds = IsDelta(sn);
        if (dt is null && ds is null)
        {
            return ReductionStatus.DefUnknown;
        }
        if (dt is not null && ds is null)
        {
            Expr? snNew = TryUnfoldProjApp(sn);
            if (snNew is not null)
            {
                sn = snNew;
            }
            else
            {
                if (Stats.Enabled)
                {
                    Stats.CountUnfold(dt!.Name);
                }
                tn = WhnfCore(UnfoldLazy(tn), false, true);
            }
        }
        else if (dt is null && ds is not null)
        {
            Expr? tnNew = TryUnfoldProjApp(tn);
            if (tnNew is not null)
            {
                tn = tnNew;
            }
            else
            {
                if (Stats.Enabled)
                {
                    Stats.CountUnfold(ds!.Name);
                }
                sn = WhnfCore(UnfoldLazy(sn), false, true);
            }
        }
        else
        {
            int c = ReducibilityHints.Compare(HintsOf(dt!), HintsOf(ds!));
            if (c < 0)
            {
                if (Stats.Enabled)
                {
                    Stats.CountUnfold(dt!.Name);
                }
                tn = WhnfCore(UnfoldLazy(tn), false, true);
            }
            else if (c > 0)
            {
                if (Stats.Enabled)
                {
                    Stats.CountUnfold(ds!.Name);
                }
                sn = WhnfCore(UnfoldLazy(sn), false, true);
            }
            else
            {
                if (tn is AppExpr && sn is AppExpr && dt!.Name.Equals(ds!.Name) && HintsOf(dt).IsRegular)
                {
                    // Same head with the same height: if the arguments agree we are done without unfolding.
                    if (!FailedBefore(tn, sn))
                    {
                        bool? same = TryArgsBeforeUnfold(tn, sn);
                        if (same == true)
                        {
                            return ReductionStatus.DefEqual;
                        }
                        if (same == false)
                        {
                            CacheFailure(tn, sn);
                        }
                    }
                }
                if (Stats.Enabled)
                {
                    Stats.CountUnfold(dt!.Name);
                    Stats.CountUnfold(ds!.Name);
                }
                tn = WhnfCore(UnfoldLazy(tn), false, true);
                sn = WhnfCore(UnfoldLazy(sn), false, true);
            }
        }
        return QuickIsDefEq(tn, sn) switch
        {
            LBool.True => ReductionStatus.DefEqual,
            LBool.False => ReductionStatus.DefDiff,
            _ => ReductionStatus.Continue,
        };
    }

    /// <summary>One unfolding during lazy delta reduction, recorded as a <see cref="Rule.DeltaLazy"/> step.</summary>
    private Expr UnfoldLazy(Expr e)
    {
        Expr r = UnfoldDefinition(e)!;
        _trace?.Step(Rule.DeltaLazy, e, r);
        return r;
    }

    /// <summary>Record a literal computation e ↝ v, as an operation or as a predicate by what it returned.</summary>
    private void TraceNatLit(Expr e, Expr v) =>
        _trace?.Step(v.IsConstOf(BoolTrue) || v.IsConstOf(BoolFalse) ? Rule.NatLitPred : Rule.NatLitOp, e, v);

    /// <summary>Theorems and non-regular definitions unfold like opaque-hinted definitions.</summary>
    private static ReducibilityHints HintsOf(ConstantInfo c) => c is DefinitionInfo d ? d.Hints : ReducibilityHints.Opaque;

    private static bool IsNatZero(Expr t) => t.Equals(NatZeroExpr) || (t is LitExpr { Value: NatLiteral n } && n.Value.IsZero);

    private static Expr? IsNatSucc(Expr t)
    {
        if (t is LitExpr { Value: NatLiteral n } && !n.Value.IsZero)
        {
            return Expr.NatLit(n.Value - 1);
        }
        if (t is AppExpr a && a.Fn is ConstExpr { Levels.Length: 0 } c && c.Name.Equals(NatSucc))
        {
            return a.Arg;
        }
        return null;
    }

    private LBool IsDefEqOffset(Expr t, Expr s)
    {
        Rules.Hit(Rule.DefEqOffset);
        if (IsNatZero(t) && IsNatZero(s))
        {
            _trace?.Step(Rule.DefEqOffset, t, s);
            return LBool.True;
        }
        Expr? predT = IsNatSucc(t);
        Expr? predS = IsNatSucc(s);
        if (predT is not null && predS is not null)
        {
            int mark = _trace?.Mark() ?? 0;
            bool ok = IsDefEqCore(predT, predS);
            if (ok) { _trace?.Step(Rule.DefEqOffset, t, s, mark); }
            return ToLBool(ok);
        }
        return LBool.Undef;
    }

    private LBool LazyDeltaReduction(ref Expr tn, ref Expr sn)
    {
        while (true)
        {
            LBool r = IsDefEqOffset(tn, sn);
            if (r != LBool.Undef)
            {
                return r;
            }
            if ((!tn.HasFVar && !sn.HasFVar) || _eagerReduce)
            {
                Expr? tv = ReduceNat(tn);
                if (tv is not null)
                {
                    TraceNatLit(tn, tv);
                    return ToLBool(IsDefEqCore(tv, sn));
                }
                Expr? sv = ReduceNat(sn);
                if (sv is not null)
                {
                    TraceNatLit(sn, sv);
                    return ToLBool(IsDefEqCore(tn, sv));
                }
            }
            Expr? tnat = ReduceNative(tn);
            if (tnat is not null)
            {
                return ToLBool(IsDefEqCore(tnat, sn));
            }
            Expr? snat = ReduceNative(sn);
            if (snat is not null)
            {
                return ToLBool(IsDefEqCore(tn, snat));
            }
            switch (LazyDeltaReductionStep(ref tn, ref sn))
            {
                case ReductionStatus.Continue:
                    break;
                case ReductionStatus.DefUnknown:
                    return LBool.Undef;
                case ReductionStatus.DefEqual:
                    return LBool.True;
                case ReductionStatus.DefDiff:
                    return LBool.False;
            }
        }
    }

    private bool LazyDeltaProjReduction(ref Expr tn, ref Expr sn, Name sname, int idx)
    {
        while (true)
        {
            switch (LazyDeltaReductionStep(ref tn, ref sn))
            {
                case ReductionStatus.Continue:
                    break;
                case ReductionStatus.DefEqual:
                    return true;
                default:
                    {
                        Expr? t = ReduceProjCore(tn, sname, idx);
                        if (t is not null)
                        {
                            Expr? s = ReduceProjCore(sn, sname, idx);
                            if (s is not null)
                            {
                                return IsDefEqCore(t, s);
                            }
                        }
                        return IsDefEqCore(tn, sn);
                    }
            }
        }
    }

    private LBool TryStringLitExpansionCore(Expr t, Expr s)
    {
        if (t.IsStrLit && s is AppExpr sa && sa.Fn is ConstExpr { Levels.Length: 0 } c && c.Name.Equals(Env.StringLiteralConstructor))
        {
            return ToLBool(IsDefEqCore(Whnf(Inductive.StringLitToConstructor(Env, t)), s));
        }
        return LBool.Undef;
    }

    private LBool TryStringLitExpansion(Expr t, Expr s)
    {
        LBool r = TryStringLitExpansionCore(t, s);
        return r != LBool.Undef ? r : TryStringLitExpansionCore(s, t);
    }

    /// <summary>Two terms of a structure type with one constructor and no fields are definitionally equal.</summary>
    private bool IsDefEqUnitLike(Expr t, Expr s)
    {
        Expr tType = Whnf(Infer(t));
        if (Env.Flags438)
        {
            return IsUnitLike(tType) && IsDefEqCore(tType, Infer(s));
        }
        if (tType.GetAppFn() is not ConstExpr I || !Inductive.IsNonRecStructure(Env, I.Name))
        {
            return false;
        }
        var ival = (InductiveInfo)Env.Get(I.Name);
        var ctor = (ConstructorInfo)Env.Get(ival.Ctors[0]);
        if (ctor.NumFields != 0)
        {
            return false;
        }
        return IsDefEqCore(tType, Infer(s));
    }

    private readonly Dictionary<Expr, bool> _unitLike = new();

    /// <summary>
    /// Does the type have at most one element up to definitional equality? Since 4.38 (lean4#15372): a type with eta whose
    /// fields are all proofs or unit-like themselves, or a function into such a type.
    /// </summary>
    private bool IsUnitLike(Expr type)
    {
        if (!_unitLike.TryGetValue(type, out bool r))
        {
            r = IsUnitLikeCore(type);
            _unitLike[type] = r;
        }
        return r;
    }

    private bool IsUnitLikeCore(Expr type)
    {
        StackGuard.Check();
        type = Whnf(type);
        while (type is PiExpr pi)
        {
            type = Whnf(ExprOps.Instantiate1(pi.Body, Lctx.MkLocalDecl(pi.BinderName, pi.Domain, pi.Info)));
        }
        if (type.GetAppArgs(out Expr[] args) is not ConstExpr I || Env.Get(I.Name) is not InductiveInfo { HasEta: true } ival)
        {
            return false;
        }
        Expr ctorType = Env.Get(ival.Ctors[0]).InstantiateTypeLevelParams(I.Levels);
        for (int i = 0; i < args.Length; i++)
        {
            if (ctorType is not PiExpr pi)
            {
                return false;
            }
            ctorType = pi.Body;
        }
        ctorType = ExprOps.InstantiateRev(ctorType, args);
        while (ctorType is PiExpr pi)
        {
            if (!IsProp(pi.Domain) && !IsUnitLike(pi.Domain))
            {
                return false;
            }
            ctorType = Whnf(ExprOps.Instantiate1(pi.Body, Lctx.MkLocalDecl(pi.BinderName, pi.Domain, pi.Info)));
        }
        return true;
    }

    /// <summary>
    /// Definitional equality without the caches of <see cref="IsDefEq"/>. While tracing, a success concludes
    /// t ≡ s over every step taken since entry, and a failure rolls those steps back.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool IsDefEqCore(Expr t, Expr s)
    {
        if (_trace is null)
        {
            return IsDefEqCoreImpl(t, s);
        }
        if (_trace.TryRecallEq(Env, t, s))
        {
            return true;
        }
        int mark = _trace.Mark();
        bool ok = IsDefEqCoreImpl(t, s);
        if (ok)
        {
            _trace.Conclude(TraceKind.DefEq, t, s, mark);
            _trace.RememberEq(Env, t, s);
        }
        else
        {
            _trace.Rollback(mark);
        }
        return ok;
    }

    private bool IsDefEqCoreImpl(Expr t, Expr s)
    {
        StackGuard.Check();
        Stats.CountDefEq();
        LBool r = QuickIsDefEq(t, s);
        if (r != LBool.Undef)
        {
            return r == LBool.True;
        }

        // Proofs by reflection: a closed term against `Bool.true` is fully reduced.
        if ((!t.HasFVar || _eagerReduce) && s.IsConstOf(BoolTrue))
        {
            if (Whnf(t).IsConstOf(BoolTrue))
            {
                Rules.Hit(Rule.DefEqReflect);
                _trace?.Step(Rule.DefEqReflect, t, s);
                return true;
            }
        }

        // Lean 4.37 (lean4#15103) asks about proof irrelevance before normalizing either side, so that a proof is
        // never reduced here; earlier kernels ask after.
        bool irrelFirst = Env.Eta437;
        if (irrelFirst)
        {
            r = IsDefEqProofIrrel(t, s);
            if (r != LBool.Undef)
            {
                Rules.Hit(Rule.DefEqProofIrrel);
                _trace?.Step(Rule.DefEqProofIrrel, t, s);
                return r == LBool.True;
            }
        }

        Expr tn = WhnfCore(t, false, true);
        Expr sn = WhnfCore(s, false, true);

        if (!ReferenceEquals(tn, t) || !ReferenceEquals(sn, s))
        {
            r = QuickIsDefEq(tn, sn);
            if (r != LBool.Undef)
            {
                return r == LBool.True;
            }
        }

        if (!irrelFirst)
        {
            r = IsDefEqProofIrrel(tn, sn);
            if (r != LBool.Undef)
            {
                Rules.Hit(Rule.DefEqProofIrrel);
                _trace?.Step(Rule.DefEqProofIrrel, tn, sn);
                return r == LBool.True;
            }
        }

        r = LazyDeltaReduction(ref tn, ref sn);
        if (r != LBool.Undef)
        {
            Rules.Hit(Rule.DefEqLazyDelta);
            _trace?.Step(Rule.DefEqLazyDelta, tn, sn);
            return r == LBool.True;
        }

        if (tn is ConstExpr tc && sn is ConstExpr sc && tc.Name.Equals(sc.Name) && IsDefEqLevels(tc.Levels, sc.Levels))
        {
            Rules.Hit(Rule.DefEqConst);
            _trace?.Step(Rule.DefEqConst, tn, sn);
            return true;
        }
        if (tn is FVarExpr tf && sn is FVarExpr sf && tf.Id == sf.Id)
        {
            Rules.Hit(Rule.DefEqFVar);
            _trace?.Step(Rule.DefEqFVar, tn, sn);
            return true;
        }
        if (tn is ProjExpr tp && sn is ProjExpr sp && tp.StructName.Equals(sp.StructName) && tp.Idx == sp.Idx)
        {
            Expr tcStruct = tp.Struct;
            Expr scStruct = sp.Struct;
            if (LazyDeltaProjReduction(ref tcStruct, ref scStruct, tp.StructName, tp.Idx))
            {
                Rules.Hit(Rule.DefEqLazyDeltaProj);
                _trace?.Step(Rule.DefEqLazyDeltaProj, tn, sn);
                return true;
            }
        }

        // whnf_core again, now reducing projections with full whnf.
        Expr tnn = WhnfCore(tn);
        Expr snn = WhnfCore(sn);
        if (!ReferenceEquals(tnn, tn) || !ReferenceEquals(snn, sn))
        {
            return IsDefEqCore(tnn, snn);
        }

        if (IsDefEqApp(tn, sn))
        {
            Rules.Hit(Rule.DefEqApp);
            _trace?.Step(Rule.DefEqApp, tn, sn);
            return true;
        }
        if (TryEtaExpansion(tn, sn))
        {
            Rules.Hit(Rule.DefEqEta);
            _trace?.Step(Rule.DefEqEta, tn, sn);
            return true;
        }
        if (TryEtaStruct(tn, sn))
        {
            Rules.Hit(Rule.DefEqEtaStruct);
            _trace?.Step(Rule.DefEqEtaStruct, tn, sn);
            return true;
        }
        // Gone in 4.38, where a string literal is compared by eta and projection like any other structure.
        r = Env.Flags438 ? LBool.Undef : TryStringLitExpansion(tn, sn);
        if (r != LBool.Undef)
        {
            Rules.Hit(Rule.DefEqStringLit);
            _trace?.Step(Rule.DefEqStringLit, tn, sn);
            return r == LBool.True;
        }
        if (IsDefEqUnitLike(tn, sn))
        {
            Rules.Hit(Rule.DefEqUnitLike);
            _trace?.Step(Rule.DefEqUnitLike, tn, sn);
            return true;
        }
        return false;
    }

    /// <summary>
    /// When true, failed definitional-equality checks are cached too. The reference kernel caches only successes
    /// (definitional equality is not transitive, so reusing a failure can make the check stricter), which on some
    /// Mathlib declarations repeats the same failing comparison hundreds of times. A cached failure can never turn a
    /// rejection into an acceptance, so this mode accepts a subset of what the faithful mode accepts; callers re-check
    /// a rejected declaration with <see cref="FaithfulScope"/> before reporting it. Default: on.
    /// </summary>
    public static bool CacheFailures { get; set; } = System.Environment.GetEnvironmentVariable("TENET_NO_FAILURE_CACHE") is null;

    [ThreadStatic] private static bool t_faithful;
    private readonly bool _cacheFailures;

    /// <summary>Disables failure caching for checkers created on this thread while the scope is alive.</summary>
    public readonly struct FaithfulScope : IDisposable
    {
        private readonly bool _entered;
        private readonly bool _saved;
        public FaithfulScope()
        {
            _entered = true;
            _saved = t_faithful;
            t_faithful = true;
        }
        public void Dispose()
        {
            if (_entered)
            {
                t_faithful = _saved;
            }
        }
    }

    /// <summary>True when checkers created now run the reference algorithm without failure caching.</summary>
    public static bool InFaithfulScope => t_faithful;

    /// <summary>Definitional equality. Sound but incomplete; results are cached per checker.</summary>
    public bool IsDefEq(Expr t, Expr s)
    {
        if (_cacheFailures && FailedBefore(t, s))
        {
            return false;
        }
        if (_probingArgs && _tooDeep is not null && _tooDeep.Contains(OrderPair(t, s)))
        {
            throw new RecursionLimitException();
        }
        bool r = IsDefEqCore(t, s);
        if (r)
        {
            CacheSuccess(t, s);
        }
        else if (_cacheFailures)
        {
            CacheFailure(t, s);
        }
        return r;
    }


    /// <summary>Eta-expand <paramref name="e"/> to a lambda over all arguments of its Pi type.</summary>
    public Expr EtaExpand(Expr e)
    {
        var fvars = new List<Expr>();
        Expr it = e;
        while (it is LamExpr lam)
        {
            Expr d = ExprOps.InstantiateRev(lam.Domain, fvars);
            fvars.Add(Lctx.MkLocalDecl(lam.BinderName, d, lam.Info));
            it = lam.Body;
        }
        it = ExprOps.InstantiateRev(it, fvars);
        Expr itType = Whnf(Infer(it));
        if (itType is not PiExpr)
        {
            return e;
        }
        var args = new List<Expr>();
        while (itType is PiExpr pi)
        {
            Expr arg = Lctx.MkLocalDecl(pi.BinderName, pi.Domain, pi.Info);
            args.Add(arg);
            fvars.Add(arg);
            itType = Whnf(ExprOps.Instantiate1(pi.Body, arg));
        }
        return Lctx.MkLambda(fvars, Expr.MkApp(it, args));
    }
}
