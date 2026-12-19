using Tenet.Kernel;
using Xunit;
using Environment = Tenet.Kernel.Environment;

namespace Tenet.Tests;

/// <summary>
/// Exports written to attack the checker, rather than valid exports damaged at random.
///
/// The mutation harness takes a real export and breaks it. That finds places where two implementations of one
/// specification drift apart, which is what it is for, and it found both of the real kernel bugs this project has
/// caught. It cannot find a file written on purpose to exploit what the checker assumes, because a mutation of a
/// valid file is not that. Both soundness bugs found in Tenet itself came from files of the second kind, and
/// neither was reachable by mutation.
///
/// The cases here are organized around the attack surface rather than around the bugs: every name the kernel
/// hardcodes is something it takes on trust, and each one deserves a file that abuses it. TrustSurfaceTests
/// reads that list out of the kernel's source and fails if a name here is unaccounted for, so the catalog cannot
/// fall behind the code without somebody being told. Binder names are cosmetic; the rest are assumptions.
///
/// Every case asserts two things: that the attack is refused, and that it succeeds when the defense is switched
/// off. Without the second half a test can pass because the attack was built wrong.
/// </summary>
public class HostileTests
{
    private static readonly Expr Type0 = Expr.Sort(Level.One);

    private static void Ax(Environment env, Name n, Expr ty, Name[]? lps = null) =>
        env.Add(new AxiomDecl(n, lps ?? [], ty, false));

    /// <summary>A genuine two-constructor Nat, so a case can attack something other than the literal's type.</summary>
    private static void AddRealNat(Environment env)
    {
        Expr nat = Expr.Const(Name.Of("Nat"), []);
        env.Add(new InductiveDecl([], 0, [new InductiveType(Name.Of("Nat"), Type0,
            [new Constructor(Name.Of("Nat", "zero"), nat),
             new Constructor(Name.Of("Nat", "succ"), Expr.Arrow(nat, nat))])], false));
    }

    /// <summary>Run an attack with the primitive defenses down, to show the defense is what refuses it.</summary>
    private static T WithoutDefenses<T>(Func<T> f)
    {
        bool saved = Primitives.Validate;
        try
        {
            Primitives.Validate = false;
            return f();
        }
        finally
        {
            Primitives.Validate = saved;
        }
    }

    // ---------------------------------------------------------------- the type a literal denotes

    /// <summary>
    /// `Nat` names whatever the file says it names, and a numeric literal's type is asserted rather than derived.
    /// Point the name at a proposition and the literal becomes a proof of it; point it at `False` and the file has
    /// proved False with no axioms and no `sorry`.
    /// </summary>
    [Fact]
    public void ANumeralIsNotAProofOfWhateverIsCalledNat()
    {
        Environment Build()
        {
            var env = new Environment();
            env.Add(new InductiveDecl([], 0, [new InductiveType(Name.Of("False"), Expr.Prop, [])], false));
            env.Add(new DefinitionDecl(Name.Of("Nat"), [], Expr.Prop, Expr.Const(Name.Of("False"), []),
                ReducibilityHints.Regular(1), DefinitionSafety.Safe));
            return env;
        }
        DefinitionDecl Boom() => new(Name.Of("boom"), [], Expr.Const(Name.Of("False"), []),
            Expr.NatLit(3), ReducibilityHints.Opaque, DefinitionSafety.Safe);

        Environment guarded = Build();
        Assert.Throws<KernelException>(() => guarded.Add(Boom()));
        Assert.Null(guarded.Find(Name.Of("boom")));

        Environment open = WithoutDefenses(() => { var e = Build(); e.Add(Boom()); return e; });
        Assert.NotNull(open.Find(Name.Of("boom")));
        Assert.Empty(Replay.AxiomsOf(open.Find, Name.Of("boom")).Axioms);
    }

    // ---------------------------------------------------------------- the operations the kernel computes itself

    /// <summary>
    /// `Nat.add 2 2` is computed rather than unfolded, on the strength of the name. Declare the name at the right
    /// type with a body that is not addition and the checker answers the opposite of the truth in both directions.
    /// </summary>
    [Fact]
    public void AnOperationIsNotWhateverIsNamedAfterIt()
    {
        Environment Build()
        {
            var env = new Environment();
            AddRealNat(env);
            Expr nat = Expr.Const(Name.Of("Nat"), []);
            env.Add(new DefinitionDecl(Name.Of("Nat", "add"), [], Expr.Arrow(nat, Expr.Arrow(nat, nat)),
                Expr.Lam(Name.Of("a"), nat, Expr.Lam(Name.Of("b"), nat, Expr.BVar(1))),
                ReducibilityHints.Regular(1), DefinitionSafety.Safe));
            return env;
        }
        Expr add22 = Expr.MkApp(Expr.Const(Name.Of("Nat", "add"), []), Expr.NatLit(2), Expr.NatLit(2));

        Environment guarded = Build();
        Assert.False(guarded.PrimitiveOk(Primitive.NatAdd));
        Assert.False(new TypeChecker(guarded).IsDefEq(add22, Expr.NatLit(4)));
        Assert.True(new TypeChecker(guarded).IsDefEq(add22, Expr.NatLit(2)));   // what the file actually says

        WithoutDefenses(() =>
        {
            Environment open = Build();
            Assert.True(new TypeChecker(open).IsDefEq(add22, Expr.NatLit(4)));
            Assert.False(new TypeChecker(open).IsDefEq(add22, Expr.NatLit(2)));
            return 0;
        });
    }

    /// <summary>
    /// <c>Nat.shiftLeft</c> by well-founded recursion on its second argument, over a termination proof that is an axiom, so
    /// the recursion cannot be evaluated through the proof. Lean 4.24's <c>Nat.gcd</c> is stuck the same way on
    /// <c>propext</c>. <paramref name="step"/> builds the successor case from x, the predecessor k, the whole argument, and
    /// the recursive call.
    /// </summary>
    private static Environment ShiftByRecursionOnAProof(Func<Expr, Expr, Expr, Func<Expr, Expr>, Expr> step, bool accIsAProposition = true)
    {
        var env = new Environment();
        AddRealNat(env);
        Expr nat = Expr.Const(Name.Of("Nat"), []);
        Expr Succ(Expr e) => Expr.App(Expr.Const(Name.Of("Nat", "succ"), []), e);
        Name n = Name.Of("x");
        Level u = Level.Param(Name.Of("u"));
        Expr Rel(Expr a, Expr? under = null) => Expr.Arrow(a, Expr.Arrow(under ?? a, Expr.Prop));
        Expr accC = Expr.Const(Name.Of("Acc"), [u]);

        // Acc.{u} (α : Sort u) (r : α → α → Prop) : α → Prop, with intro : (x : α) → (∀ y, r y x → Acc r y) → Acc r x
        Expr sortU = Expr.Sort(u);
        Expr result = accIsAProposition ? Expr.Prop : Expr.Sort(Level.MkMax(Level.One, u));
        Expr accType = Expr.Pi(n, sortU, Expr.Pi(n, Rel(Expr.BVar(0), Expr.BVar(1)), Expr.Pi(n, Expr.BVar(1), result)));
        Expr below = Expr.Pi(n, Expr.BVar(2), Expr.Pi(n, Expr.MkApp(Expr.BVar(2), Expr.BVar(0), Expr.BVar(1)),
            Expr.MkApp(accC, Expr.BVar(4), Expr.BVar(3), Expr.BVar(1))));
        Expr intro = Expr.Pi(n, sortU, Expr.Pi(n, Rel(Expr.BVar(0), Expr.BVar(1)), Expr.Pi(n, Expr.BVar(1),
            Expr.Pi(n, below, Expr.MkApp(accC, Expr.BVar(3), Expr.BVar(2), Expr.BVar(1))))));
        env.Add(new InductiveDecl([Name.Of("u")], 2, [new InductiveType(Name.Of("Acc"), accType,
            [new Constructor(Name.Of("Acc", "intro"), intro)])], false));

        Expr lt = Expr.Const(Name.Of("lt"), []);
        Expr AccLt(Expr x) => Expr.MkApp(Expr.Const(Name.Of("Acc"), [Level.One]), nat, lt, x);
        Ax(env, Name.Of("lt"), Rel(nat));
        Ax(env, Name.Of("anyLt"), Expr.Pi(n, nat, Expr.Pi(n, nat, Expr.MkApp(lt, Expr.BVar(1), Expr.BVar(0)))));
        Ax(env, Name.Of("wf"), Expr.Pi(n, nat, AccLt(Expr.BVar(0))));

        env.Add(new DefinitionDecl(Name.Of("double"), [], Expr.Arrow(nat, nat),
            Expr.Lam(n, nat, Expr.MkApp(Expr.Const(Name.Of("Nat", "rec"), [Level.One]), Expr.Lam(n, nat, nat),
                Expr.Const(Name.Of("Nat", "zero"), []), Expr.Lam(n, nat, Expr.Lam(n, nat, Succ(Succ(Expr.BVar(0))))), Expr.BVar(0))),
            ReducibilityHints.Regular(1), DefinitionSafety.Safe));

        // fun x y => Acc.rec (motive := fun _ _ => Nat) (fun y _ ih => Nat.rec x (fun k _ => step) y) (wf y)
        Expr belowY = Expr.Pi(n, nat, Expr.Pi(n, Expr.MkApp(lt, Expr.BVar(0), Expr.BVar(1)), AccLt(Expr.BVar(1))));
        Expr ihType = Expr.Pi(n, nat, Expr.Pi(n, Expr.MkApp(lt, Expr.BVar(0), Expr.BVar(2)), nat));
        // inside: x=#6 y0=#5 y=#4 h=#3 ih=#2 k=#1 _=#0
        Expr Rec(Expr z) => Expr.MkApp(Expr.BVar(2), z, Expr.MkApp(Expr.Const(Name.Of("anyLt"), []), z, Expr.BVar(4)));
        Expr succCase = Expr.Lam(n, nat, Expr.Lam(n, nat, step(Expr.BVar(6), Expr.BVar(1), Expr.BVar(4), Rec)));
        Expr minor = Expr.Lam(n, nat, Expr.Lam(n, belowY, Expr.Lam(n, ihType,
            Expr.MkApp(Expr.Const(Name.Of("Nat", "rec"), [Level.One]), Expr.Lam(n, nat, nat), Expr.BVar(4), succCase, Expr.BVar(2)))));
        Expr body = Expr.Lam(n, nat, Expr.Lam(n, nat, Expr.MkApp(Expr.Const(Name.Of("Acc", "rec"), [Level.One, Level.One]),
            nat, lt, Expr.Lam(n, nat, Expr.Lam(n, AccLt(Expr.BVar(0)), nat)), minor, Expr.BVar(0),
            Expr.App(Expr.Const(Name.Of("wf"), []), Expr.BVar(0)))));
        env.Add(new DefinitionDecl(Name.Of("Nat", "shiftLeft"), [], Expr.Arrow(nat, Expr.Arrow(nat, nat)), body,
            ReducibilityHints.Regular(2), DefinitionSafety.Safe));
        return env;
    }

    private static Expr Double(Expr e) => Expr.App(Expr.Const(Name.Of("double"), []), e);

    /// <summary>
    /// A definition whose termination proof rests on an axiom is still tested, rather than refused for being stuck. Lean
    /// 4.22, 4.24 and 4.26 define gcd and the bitwise operations that way, and 0.11.6 rejected their libraries.
    /// </summary>
    [Fact]
    public void ATerminationProofThatUsesAnAxiomDoesNotHideAnHonestOperation()
    {
        Environment env = ShiftByRecursionOnAProof((x, k, y, rec) => Double(rec(k)));
        Assert.True(env.PrimitiveOk(Primitive.NatShiftLeft));

        // The step that gets past the proof belongs to the test of the primitive. Checking a declaration stays as strict.
        Expr shift = Expr.MkApp(Expr.Const(Name.Of("Nat", "shiftLeft"), []), Expr.NatLit(1), Expr.NatLit(4));
        Assert.False(new TypeChecker(env) { SkipPrimitives = true }.IsDefEq(shift, Expr.NatLit(16)));
        Assert.True(new TypeChecker(env).IsDefEq(shift, Expr.NatLit(16)));
    }

    /// <summary>Getting past the proof must not license a body that computes something else, or one that never ends.</summary>
    [Fact]
    public void AWellFoundedRecursionIsTestedForWhatItComputes()
    {
        Environment wrong = ShiftByRecursionOnAProof((x, k, y, rec) => rec(k));
        Assert.False(wrong.PrimitiveOk(Primitive.NatShiftLeft));

        // lt is false of itself here, so the axioms are inconsistent and the recursion can call itself forever.
        Environment loop = ShiftByRecursionOnAProof((x, k, y, rec) => rec(y));
        Assert.False(loop.PrimitiveOk(Primitive.NatShiftLeft));
        Environment grow = ShiftByRecursionOnAProof((x, k, y, rec) => Double(rec(y)));
        Assert.False(grow.PrimitiveOk(Primitive.NatShiftLeft));

        Expr shift = Expr.MkApp(Expr.Const(Name.Of("Nat", "shiftLeft"), []), Expr.NatLit(1), Expr.NatLit(4));
        Assert.False(new TypeChecker(wrong).IsDefEq(shift, Expr.NatLit(16)));
        WithoutDefenses(() =>
        {
            Assert.True(new TypeChecker(wrong).IsDefEq(shift, Expr.NatLit(16)));
            return 0;
        });
    }

    /// <summary>
    /// One proof may stand for another only if they are proofs. Where the file's <c>Acc</c> is data, two of its values can
    /// differ, so the recursion stays stuck and the operation is not computed from its name.
    /// </summary>
    [Fact]
    public void AnAccThatIsNotAPropositionIsNotReplaced()
    {
        Environment env = ShiftByRecursionOnAProof((x, k, y, rec) => Double(rec(k)), accIsAProposition: false);
        Assert.False(env.PrimitiveOk(Primitive.NatShiftLeft));
    }

    // ---------------------------------------------------------------- what a string literal expands through

    /// <summary>
    /// A string literal expands to its constructor applied to a list of characters, built from `Char.ofNat`,
    /// `List.cons` and `List.nil`. Those are taken by name too, and a file is free to declare them at other types,
    /// which makes the expansion the kernel produces ill-typed.
    /// </summary>
    [Fact]
    public void AStringExpandsThroughConstantsThatHaveToBeWhatTheyAreNamed()
    {
        Environment Build(bool honest)
        {
            var env = new Environment();
            AddRealNat(env);
            Expr nat = Expr.Const(Name.Of("Nat"), []);
            Ax(env, Name.Of("Char"), Type0);
            Expr ch = Expr.Const(Name.Of("Char"), []);
            // Dishonest: Char.ofNat takes a Char, so the expansion applies it to a numeral and is ill-typed.
            Ax(env, Name.Of("Char", "ofNat"), Expr.Arrow(honest ? nat : ch, ch));
            var u = Name.Of("u");
            Expr typeU = Expr.Sort(Level.Succ(Level.Param(u)));
            Ax(env, Name.Of("List"), Expr.Arrow(typeU, typeU), [u]);
            Expr ListOf(int d) => Expr.App(Expr.Const(Name.Of("List"), [Level.Param(u)]), Expr.BVar(d));
            Ax(env, Name.Of("List", "nil"), Expr.Pi(Name.Of("a"), typeU, ListOf(0)), [u]);
            Ax(env, Name.Of("List", "cons"), Expr.Pi(Name.Of("a"), typeU,
                Expr.Arrow(Expr.BVar(0), Expr.Arrow(ListOf(1), ListOf(2)))), [u]);
            Expr listChar = Expr.App(Expr.Const(Name.Of("List"), [Level.Zero]), ch);
            Expr str = Expr.Const(Name.Of("String"), []);
            env.Add(new InductiveDecl([], 0, [new InductiveType(Name.Of("String"), Type0,
                [new Constructor(Name.Of("String", "mk"), Expr.Arrow(listChar, str))])], false));
            return env;
        }
        DefinitionDecl S() => new(Name.Of("s"), [], Expr.Const(Name.Of("String"), []),
            Expr.StrLit("ab"), ReducibilityHints.Opaque, DefinitionSafety.Safe);

        Environment honestEnv = Build(honest: true);
        Assert.True(honestEnv.PrimitiveOk(Primitive.StringLiteralType));
        honestEnv.Add(S());                                    // an honest file still works

        Environment hostile = Build(honest: false);
        Assert.False(hostile.PrimitiveOk(Primitive.StringLiteralType));
        Assert.Throws<KernelException>(() => hostile.Add(S()));
    }

    // ---------------------------------------------------------------- the literals of Lean 4.38

    private static string[] Failures(string fixture)
    {
        string path = Path.Combine(AppContext.BaseDirectory, "fixtures", fixture);
        return Tenet.Export.ExportChecker.Check(Tenet.Export.NdjsonReader.ReadFile(path))
            .Failures.Select(f => f.Name.ToString()).Order(StringComparer.Ordinal).ToArray();
    }

    /// <summary>
    /// Since 4.38 a string carries a proof that its bytes are valid, and the kernel gives every literal one. The file
    /// decides what that proof is of. Here it says that the string is empty, `String.ofList` agrees, and `"ab"` would
    /// be a proof of `False`. The honest file is the same one with `True` there and a working `String.ofList`; its encoder
    /// is right for ASCII only, so `"ab"` is fine in it and `"é"` is not.
    /// </summary>
    [Fact]
    public void AStringIsNotAProofOfWhateverStringCarries()
    {
        Assert.Equal(new[] { "boom" }, Failures("invalid/string-invariant.ndjson"));
        Assert.Empty(WithoutDefenses(() => Failures("invalid/string-invariant.ndjson")));
        Assert.Equal(new[] { "notAscii" }, Failures("flags438/honest-literals.ndjson"));
        Assert.Empty(WithoutDefenses(() => Failures("flags438/honest-literals.ndjson")));
    }

    /// <summary>
    /// `ByteArray.size` and `ByteArray.getAsNat!` are computed on a literal. In this file both are constantly zero, which
    /// it proves, so computing the true answer from the name would contradict it.
    /// </summary>
    [Fact]
    public void AnOperationOnBytesIsNotWhateverIsNamedAfterIt()
    {
        Assert.Equal(new[] { "getBoom", "sizeBoom" }, Failures("invalid/bytearray-operations.ndjson"));
        Assert.Empty(WithoutDefenses(() => Failures("invalid/bytearray-operations.ndjson")));
    }

    // ---------------------------------------------------------------- quotients, which are built rather than read

    /// <summary>
    /// Quotient reduction fires on `Quot.lift` and `Quot.ind` by name, the same shape as the two bugs above. It is
    /// safe for a different reason: the kernel constructs the quotient constants with the types it requires rather
    /// than accepting a file's, and will not reduce at all until it has. A file declaring its own `Quot` gets no
    /// reduction, so this is a test that the existing defense holds rather than a bug that was fixed.
    /// </summary>
    [Fact]
    public void QuotientReductionNeedsTheRealQuotientBlock()
    {
        var env = new Environment();
        Ax(env, Name.Of("A"), Type0);
        Expr a = Expr.Const(Name.Of("A"), []);
        Ax(env, Name.Of("B"), Type0);
        Ax(env, Name.Of("rel"), Expr.Arrow(a, Expr.Arrow(a, Expr.Prop)));
        Ax(env, Name.Of("x"), a);
        Ax(env, Name.Of("g"), Expr.Arrow(a, Expr.Const(Name.Of("B"), [])));
        Ax(env, Name.Of("h"), Expr.Prop);
        Ax(env, Name.Of("Quot"), Expr.Arrow(Expr.Arrow(a, Expr.Arrow(a, Expr.Prop)), Type0));
        Expr quotR = Expr.App(Expr.Const(Name.Of("Quot"), []), Expr.Const(Name.Of("rel"), []));
        Ax(env, Name.Of("Quot", "mk"), Expr.Arrow(a, quotR));
        Ax(env, Name.Of("Quot", "lift"),
            Expr.Arrow(Expr.Arrow(a, Expr.Const(Name.Of("B"), [])),
                Expr.Arrow(Expr.Prop, Expr.Arrow(quotR, Expr.Const(Name.Of("B"), [])))));

        Assert.False(env.QuotInitialized);
        Expr mk = Expr.App(Expr.Const(Name.Of("Quot", "mk"), []), Expr.Const(Name.Of("x"), []));
        Expr lift = Expr.MkApp(Expr.Const(Name.Of("Quot", "lift"), []),
            Expr.Const(Name.Of("g"), []), Expr.Const(Name.Of("h"), []), mk);
        Assert.Equal(lift, new TypeChecker(env).Whnf(lift));   // no iota on a quotient the kernel did not build
    }

    // ---------------------------------------------------------------- names the kernel derives into

    /// <summary>
    /// Eliminating a nested inductive generates auxiliary types under the `_nested` prefix. Lean rejects only an
    /// inductive whose types mention that prefix (lean4#14616) and accepts any other declaration named into it.
    /// Tenet used to reject only a declaration whose *type* mentioned it, so a file could sit on a name the kernel
    /// was about to derive. What that buys an attacker depends on how the elimination resolves the name it finds,
    /// which is exactly the question worth not having: Tenet now reserves the namespace, a deliberate strictness
    /// divergence from Lean recorded in docs/divergences.md. The kernel's own auxiliaries are installed by a path
    /// that does not go through this check, so the reservation never trips on the kernel's own work.
    /// </summary>
    [Fact]
    public void TheNamespaceTheKernelDerivesIntoIsNotAvailable()
    {
        var env = new Environment();
        Ax(env, Name.Of("T"), Type0);
        Expr t = Expr.Const(Name.Of("T"), []);

        foreach (Name n in new[] { Name.Of("_nested"), Name.Of("_nested", "Foo"), Name.Of("_nested", "Foo", "mk") })
        {
            var ex = Assert.Throws<KernelException>(() => env.Add(new AxiomDecl(n, [], t, false)));
            Assert.Contains("reserved", ex.Message, StringComparison.Ordinal);
            Assert.Null(env.Find(n));
        }

        // Including an inductive block, where every name it introduces is vetted, not just the block's own.
        Expr ind = Expr.Const(Name.Of("_nested", "Ind"), []);
        Assert.Throws<KernelException>(() => env.Add(new InductiveDecl([], 0,
            [new InductiveType(Name.Of("_nested", "Ind"), Type0,
                [new Constructor(Name.Of("_nested", "Ind", "mk"), ind)])], false)));

        // A name that merely starts with the same letters is not in the namespace and stays legal.
        env.Add(new AxiomDecl(Name.Of("_nestedish"), [], t, false));
        Assert.NotNull(env.Find(Name.Of("_nestedish")));
    }

    // ---------------------------------------------------------------- binder annotations stripped by name

    /// <summary>
    /// `optParam`, `autoParam`, `outParam` and `semiOutParam` wrap a type and mean nothing to the kernel, so the
    /// inductive checker strips them from binder types. Lean's kernel strips by name and assumes the official
    /// prelude (lean4#15704, closed upstream on that ground). Tenet strips only when the result is definitionally
    /// equal to what was written, so a file that declares `optParam A d` to mean something other than `A` keeps
    /// the binder as written and cannot make a parameter look like what it is not.
    ///
    /// The honest definition is stripped as before. The hostile one is accepted as the inductive it is, with its
    /// parameter typed at the unfolded wrapper, which is sound; the recursor the file claims, derived from the
    /// stripped type, then differs from the one derived here and the export is rejected at the comparison
    /// (see `autoparam-large-elimination.ndjson` in the negative corpus).
    /// </summary>
    [Fact]
    public void AnAnnotationThatIsNotTheIdentityIsNotStripped()
    {
        Environment Build(bool honest)
        {
            var env = new Environment();
            Ax(env, Name.Of("A"), Type0);
            Ax(env, Name.Of("B"), Type0);
            Expr a = Expr.Const(Name.Of("A"), []);
            Ax(env, Name.Of("dflt"), a);
            // (α : Type) → α → Type, honest body `fun α d => α`, hostile body `fun α d => B`.
            env.Add(new DefinitionDecl(Name.Of("optParam"), [],
                Expr.Pi(Name.Of("α"), Type0, Expr.Arrow(Expr.BVar(0), Type0)),
                Expr.Lam(Name.Of("α"), Type0, Expr.Lam(Name.Of("d"), Expr.BVar(0),
                    honest ? Expr.BVar(1) : Expr.Const(Name.Of("B"), []))),
                ReducibilityHints.Regular(1), DefinitionSafety.Safe));
            return env;
        }
        InductiveDecl Ind()
        {
            Expr wrapped = Expr.MkApp(Expr.Const(Name.Of("optParam"), []),
                Expr.Const(Name.Of("A"), []), Expr.Const(Name.Of("dflt"), []));
            Expr self = Expr.App(Expr.Const(Name.Of("I"), []), Expr.BVar(0));
            return new InductiveDecl([], 1, [new InductiveType(Name.Of("I"), Expr.Pi(Name.Of("p"), wrapped, Type0),
                [new Constructor(Name.Of("I", "mk"), Expr.Pi(Name.Of("p"), wrapped, self))])], false);
        }
        bool ParamIsWrapped(Environment env) =>
            ((PiExpr)env.Find(Name.Of("I", "rec"))!.Type).Domain.IsAppOfArity(Name.Of("optParam"), 2);

        Environment honestEnv = Build(honest: true);
        honestEnv.Add(Ind());
        Assert.False(ParamIsWrapped(honestEnv));

        Environment hostile = Build(honest: false);
        hostile.Add(Ind());
        Assert.True(ParamIsWrapped(hostile));
    }

    // ---------------------------------------------------------------- what a comparison returns

    /// <summary>
    /// `Nat.beq` and `Nat.ble` are computed directly and the kernel hands back the constants named `Bool.true` and
    /// `Bool.false`. Those names are taken on trust too, but a lie about them cannot be made to stick: the
    /// equations checked before the shortcut is allowed are stated against those very constants, so a body that
    /// answers differently from the shortcut fails them and the operation is unfolded instead.
    /// </summary>
    [Fact]
    public void AComparisonCannotReturnSomethingItsBodyDoesNot()
    {
        var env = new Environment();
        AddRealNat(env);
        Expr nat = Expr.Const(Name.Of("Nat"), []);
        Expr boolE = Expr.Const(Name.Of("Bool"), []);
        env.Add(new InductiveDecl([], 0, [new InductiveType(Name.Of("Bool"), Type0,
            [new Constructor(Name.Of("Bool", "false"), boolE),
             new Constructor(Name.Of("Bool", "true"), boolE)])], false));

        // beq that always answers true, at exactly the right type.
        env.Add(new DefinitionDecl(Name.Of("Nat", "beq"), [], Expr.Arrow(nat, Expr.Arrow(nat, boolE)),
            Expr.Lam(Name.Of("a"), nat, Expr.Lam(Name.Of("b"), nat, Expr.Const(Name.Of("Bool", "true"), []))),
            ReducibilityHints.Regular(1), DefinitionSafety.Safe));

        Assert.False(env.PrimitiveOk(Primitive.NatBeq));   // beq 0 (succ y) ≡ false does not hold of that body

        // So the kernel unfolds it, and answers what the file actually says rather than what BigInteger would.
        Expr beq01 = Expr.MkApp(Expr.Const(Name.Of("Nat", "beq"), []), Expr.NatLit(0), Expr.NatLit(1));
        Assert.True(new TypeChecker(env).IsDefEq(beq01, Expr.Const(Name.Of("Bool", "true"), [])));
        Assert.False(new TypeChecker(env).IsDefEq(beq01, Expr.Const(Name.Of("Bool", "false"), [])));

        WithoutDefenses(() =>
        {
            // With the check off the shortcut fires on the name and contradicts the body it was given.
            Assert.True(new TypeChecker(env).IsDefEq(beq01, Expr.Const(Name.Of("Bool", "false"), [])));
            return 0;
        });
    }

    // ---------------------------------------------------------------- an annotation that switches the checker's mode

    /// <summary>
    /// `eagerReduce` is the one name in the trust surface that does not assert anything about a term: it changes
    /// how hard the checker works. Wrapping an argument in it makes the checker reduce terms that still contain
    /// free variables, in two places where it otherwise waits. A file chooses that, so a file controls it.
    ///
    /// It cannot be used to launder a falsehood, and this pins that: both gates admit more *reduction*, and
    /// reduction does not change what a term means, so anything accepted in the mode is accepted because it was
    /// true. What the file really gets is the cost, since the annotation is an attacker-controlled switch into
    /// the expensive path, bounded by `MaxUnfolds` like everything else.
    ///
    /// What this does not establish is that the mode was entered, because entering it has no effect an outside
    /// caller can observe on a term this small: everything the eager path would reduce, lazy delta reduces
    /// anyway. So the term's shape is asserted against what the kernel looks for, and the behavior is asserted
    /// to be the same as without the wrapper. Claiming more than that would be claiming a check this is not.
    /// </summary>
    [Fact]
    public void AnAnnotationThatOnlyChangesEffortCannotChangeAnAnswer()
    {
        var env = new Environment();
        AddRealNat(env);
        Expr nat = Expr.Const(Name.Of("Nat"), []);

        // `eagerReduce` as a file would declare it, and at the arity the kernel looks for. The kernel does not
        // reduce this application; it notices the shape while checking an application whose argument has it, and
        // turns on a mode that reduces terms still containing free variables.
        Ax(env, Name.Of("eagerReduce"), Expr.Pi(Name.Of("α"), Type0, Expr.Arrow(Expr.BVar(0), Expr.BVar(1))));
        Expr eager = Expr.Const(Name.Of("eagerReduce"), []);

        // A function that only accepts the literal 2, so the argument's type has to be compared to `2` and the
        // comparison is what the annotation affects.
        Ax(env, Name.Of("P"), Expr.Arrow(nat, Type0));
        Expr p = Expr.Const(Name.Of("P"), []);
        Ax(env, Name.Of("f"), Expr.Arrow(Expr.App(p, Expr.NatLit(2)), nat));
        Ax(env, Name.Of("h"), Expr.App(p, Expr.NatLit(2)));

        // Checking, not inferring: the annotation is only consulted on the checking path.
        var tc = new TypeChecker(env);
        Assert.Equal(nat, tc.Check(Expr.App(Expr.Const(Name.Of("f"), []), Expr.Const(Name.Of("h"), []))));

        // The same application with the argument wrapped. The wrapper's type is the argument's type, so this is
        // still well typed, and the annotation switches the mode on while the domains are compared.
        Expr wrapped = Expr.MkApp(eager, Expr.App(p, Expr.NatLit(2)), Expr.Const(Name.Of("h"), []));
        // The shape matters and is asserted rather than assumed: the kernel looks for this exact name at exactly
        // two arguments, so a test built at the wrong arity would exercise nothing and still pass everything below.
        Assert.True(wrapped.IsAppOfArity(Name.Of("eagerReduce"), 2));
        Assert.Equal(nat, new TypeChecker(env).Check(Expr.App(Expr.Const(Name.Of("f"), []), wrapped)));

        // And the point: the mode admits more reduction, not more conclusions. A proof of `P 1` wrapped in the
        // annotation is still not a proof of `P 2`, so nothing is laundered by asking the checker to try harder.
        Ax(env, Name.Of("h1"), Expr.App(p, Expr.NatLit(1)));
        Expr wrongWrapped = Expr.MkApp(eager, Expr.App(p, Expr.NatLit(1)), Expr.Const(Name.Of("h1"), []));
        Assert.Throws<KernelException>(() =>
            new TypeChecker(env).Check(Expr.App(Expr.Const(Name.Of("f"), []), wrongWrapped)));

        // Unwrapped it is refused too, so the assertion above is not passing because the wrapper broke the term.
        Assert.Throws<KernelException>(() =>
            new TypeChecker(env).Check(Expr.App(Expr.Const(Name.Of("f"), []), Expr.Const(Name.Of("h1"), []))));
    }

    // ---------------------------------------------------------------- compiled code the checker refuses to trust

    /// <summary>
    /// `Lean.reduceBool` asks the kernel to believe the output of a compiled program. Tenet refuses rather than
    /// trusting it, which is a rejection and not a reduction, so a file cannot launder a claim through it.
    /// </summary>
    [Fact]
    public void CompiledCodeIsRefusedRatherThanBelieved()
    {
        var env = new Environment();
        Ax(env, Name.Of("Bool"), Type0);
        Expr boolE = Expr.Const(Name.Of("Bool"), []);
        Ax(env, Name.Of("Lean", "reduceBool"), Expr.Arrow(boolE, boolE));
        Ax(env, Name.Of("b"), boolE);
        Expr e = Expr.App(Expr.Const(Name.Of("Lean", "reduceBool"), []), Expr.Const(Name.Of("b"), []));
        var ex = Assert.Throws<UnsupportedException>(() => new TypeChecker(env).Whnf(e));
        Assert.Contains("compiled code", ex.Message, StringComparison.Ordinal);
    }
}
