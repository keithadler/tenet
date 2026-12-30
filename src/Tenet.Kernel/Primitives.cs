namespace Tenet.Kernel;

/// <summary>
/// The primitives whose meaning the kernel assumes rather than derives.
///
/// Reducing <c>Nat.add 2 2</c> by adding two BigIntegers is a shortcut past the declaration's own body, and the
/// kernel takes it on the strength of the name alone. That is safe for Lean, which ships its prelude and does not
/// support replacing it. It is not safe here: Tenet's whole purpose is checking a file somebody else produced, and
/// an export is free to declare <c>Nat.add</c> as anything of the right type. Declared as <c>fun a b =&gt; a</c>,
/// the honest value of <c>Nat.add 2 2</c> is 2, and a name-dispatched shortcut answers 4. The checker then accepts
/// a false equation and rejects the true one.
///
/// So a shortcut is taken only for a constant whose defining equations have been checked. The equations are stated
/// over free variables, not over literals, which is what makes them worth checking: <c>add x 0 ≡ x</c> and
/// <c>add x (succ y) ≡ succ (add x y)</c> hold of addition and of nothing else on <c>Nat</c>, and neither can be
/// satisfied by an accelerated path, since acceleration needs literal arguments and these have none.
///
/// A constant that fails, or that this file does not know how to state equations for, is not rejected. It is
/// checked the ordinary way, by unfolding its body, which is slower and always right. Rejecting would turn a
/// legitimate but unusual prelude into a failure; declining to take the shortcut cannot.
///
/// The approach is lean4lean's (<c>Lean4Lean.Primitive.checkDef</c>), which validates the same equations and does
/// reject on failure. Lean's own kernel checks none of this, which lean4lean's divergences file states plainly.
/// </summary>
public enum Primitive
{
    /// <summary>The type a numeric literal denotes: the inductive Nat, with zero and succ and nothing else.</summary>
    NatLiteralType,

    /// <summary>The type a string literal denotes, together with the constructor its expansion goes through.</summary>
    StringLiteralType,

    /// <summary>The type a byte array literal denotes (Lean 4.38): a structure over an array of <c>UInt8</c>.</summary>
    ByteArrayLiteralType,

    ByteArraySize, ByteArrayGetAsNat,

    NatSucc, NatPred, NatAdd, NatSub, NatMul, NatPow, NatBeq, NatBle,
    NatDiv, NatMod, NatGcd, NatLand, NatLor, NatXor, NatShiftLeft, NatShiftRight,
}

/// <summary>Whether a primitive may be short-circuited in this environment, decided once and remembered.</summary>
public static class Primitives
{
    /// <summary>Turn the check off and take every shortcut on the name alone, as Lean's kernel does.</summary>
    public static bool Validate { get; set; } =
        System.Environment.GetEnvironmentVariable("TENET_NO_PRIMITIVE_CHECK") is null;

    private static readonly Name Nat = Name.Of("Nat");
    private static readonly Name Bool = Name.Of("Bool");

    private static Name NameOf(Primitive p) => p switch
    {
        Primitive.NatLiteralType => Nat,
        Primitive.StringLiteralType => Name.Of("String"),
        Primitive.ByteArrayLiteralType => Name.Of("ByteArray"),
        Primitive.ByteArraySize => Name.Of("ByteArray", "size"),
        Primitive.ByteArrayGetAsNat => Name.Of("ByteArray", "getAsNat!"),
        Primitive.NatSucc => Name.Of("Nat", "succ"),
        Primitive.NatPred => Name.Of("Nat", "pred"),
        Primitive.NatAdd => Name.Of("Nat", "add"),
        Primitive.NatSub => Name.Of("Nat", "sub"),
        Primitive.NatMul => Name.Of("Nat", "mul"),
        Primitive.NatPow => Name.Of("Nat", "pow"),
        Primitive.NatBeq => Name.Of("Nat", "beq"),
        Primitive.NatBle => Name.Of("Nat", "ble"),
        Primitive.NatDiv => Name.Of("Nat", "div"),
        Primitive.NatMod => Name.Of("Nat", "mod"),
        Primitive.NatGcd => Name.Of("Nat", "gcd"),
        Primitive.NatLand => Name.Of("Nat", "land"),
        Primitive.NatLor => Name.Of("Nat", "lor"),
        Primitive.NatXor => Name.Of("Nat", "xor"),
        Primitive.NatShiftLeft => Name.Of("Nat", "shiftLeft"),
        Primitive.NatShiftRight => Name.Of("Nat", "shiftRight"),
        _ => throw new KernelException("unknown primitive"),
    };

    /// <summary>
    /// Equations pin the meaning; a type alone does not. Where this file knows the equations, it checks them and a
    /// pass licenses the shortcut. Where it does not, it checks the type only, which catches a constant of the
    /// wrong shape but not one of the right shape and the wrong body. The rest, div and mod and gcd and the
    /// bitwise operations, are defined by recursions whose unfolding is not a pair of clauses, so an equation over
    /// free variables cannot reduce; those are exercised at sampled values instead. That catches a substituted
    /// implementation and does not prove agreement everywhere, which is why the distinction is reported rather
    /// than smoothed over. Stating their clause forms properly is the work that would close it.
    /// </summary>
    public static bool EquationsKnown(Primitive p) => p is
        Primitive.NatSucc or Primitive.NatPred or Primitive.NatAdd or Primitive.NatSub
        or Primitive.NatMul or Primitive.NatPow or Primitive.NatBeq or Primitive.NatBle
        or Primitive.ByteArraySize or Primitive.ByteArrayGetAsNat;

    /// <summary>Check one primitive against its equations. Never throws: a primitive that does not check is one the kernel will not shortcut.</summary>
    internal static bool Check(Environment env, Primitive p)
    {
        try
        {
            return CheckCore(env, p);
        }
        catch (KernelException)
        {
            return false;
        }
    }

    private static bool CheckCore(Environment env, Primitive p)
    {
        switch (p)
        {
            case Primitive.StringLiteralType:
                return env.Flags438 ? CheckStringStructure(env) : CheckStringLiteralType(env);
            case Primitive.ByteArrayLiteralType:
                return CheckByteArrayType(env);
            case Primitive.ByteArraySize or Primitive.ByteArrayGetAsNat:
                return Ok(env, Primitive.ByteArrayLiteralType) && CheckByteArrayOp(env, p);
        }
        if (env.Find(Nat) is not InductiveInfo natInd)
        {
            return false;
        }
        // Nat itself has to be the two-constructor type the literal representation assumes. This is what makes a
        // numeric literal mean a number: without it, `3` is a term of whatever the environment happens to call
        // Nat, and if that is a proposition then `3` is a proof of it.
        // It has to be a type, too: an inductive `Nat : Prop` with these two constructors has every literal equal to
        // every other by proof irrelevance, so `0 = 1`.
        if (natInd.LevelParams.Length != 0 || !natInd.Type.Equals(Expr.Sort(Level.One))
            || natInd.NumParams != 0 || natInd.NumIndices != 0 || natInd.Ctors.Length != 2
            || !natInd.Ctors[0].Equals(Name.Of("Nat", "zero")) || !natInd.Ctors[1].Equals(Name.Of("Nat", "succ")))
        {
            return false;
        }
        if (env.Find(Name.Of("Nat", "zero")) is not ConstructorInfo z || !z.Type.Equals(Expr.Const(Nat, []))
            || env.Find(Name.Of("Nat", "succ")) is not ConstructorInfo sc
            || !sc.Type.Equals(Expr.Arrow(Expr.Const(Nat, []), Expr.Const(Nat, []))))
        {
            return false;
        }
        if (p == Primitive.NatLiteralType)
        {
            return true;
        }

        Name name = NameOf(p);
        ConstantInfo? info = env.Find(name);
        if (info is null || info.LevelParams.Length != 0)
        {
            return false;
        }

        Expr nat = Expr.Const(Nat, []);
        Expr zero = Expr.Const(Name.Of("Nat", "zero"), []);
        Expr Succ(Expr e) => Expr.App(Expr.Const(Name.Of("Nat", "succ"), []), e);

        // Nat.succ is a constructor, so its shape is the inductive's and there is no body to check.
        if (p == Primitive.NatSucc)
        {
            return info is ConstructorInfo && SameType(env, info.Type, Expr.Arrow(nat, nat));
        }
        if (info is not DefinitionInfo def || def.Safety != DefinitionSafety.Safe)
        {
            return false;
        }

        bool toBool = p is Primitive.NatBeq or Primitive.NatBle;
        Expr result = toBool ? Expr.Const(Bool, []) : nat;
        if (toBool && env.Find(Bool) is null)
        {
            return false;
        }
        Expr expected = p == Primitive.NatPred
            ? Expr.Arrow(nat, nat)
            : Expr.Arrow(nat, Expr.Arrow(nat, result));
        if (!SameType(env, def.Type, expected))
        {
            return false;
        }

        // The equations and samples run with every shortcut off, so a primitive cannot license itself. The equations
        // are over free variables, which no shortcut can fire on anyway; the samples are literals, where it would.
        var tc = new TypeChecker(env) { SkipPrimitives = true };
        Expr f = Expr.Const(name, []);
        Expr x = tc.Lctx.MkLocalDecl(Name.Of("x"), nat);
        Expr y = tc.Lctx.MkLocalDecl(Name.Of("y"), nat);
        Expr Ap1(Expr a) => Expr.App(f, a);
        Expr Ap2(Expr a, Expr b) => Expr.MkApp(f, a, b);

        return p switch
        {
            //  pred 0 ≡ 0                 pred (succ x) ≡ x
            Primitive.NatPred => tc.IsDefEq(Ap1(zero), zero) && tc.IsDefEq(Ap1(Succ(x)), x),

            //  add x 0 ≡ x                add x (succ y) ≡ succ (add x y)
            Primitive.NatAdd => tc.IsDefEq(Ap2(x, zero), x)
                             && tc.IsDefEq(Ap2(x, Succ(y)), Succ(Ap2(x, y))),

            //  sub x 0 ≡ x                sub x (succ y) ≡ pred (sub x y)
            Primitive.NatSub => Ok(env, Primitive.NatPred)
                             && tc.IsDefEq(Ap2(x, zero), x)
                             && tc.IsDefEq(Ap2(x, Succ(y)),
                                    Expr.App(Expr.Const(Name.Of("Nat", "pred"), []), Ap2(x, y))),

            //  mul x 0 ≡ 0                mul x (succ y) ≡ add (mul x y) x
            Primitive.NatMul => Ok(env, Primitive.NatAdd)
                             && tc.IsDefEq(Ap2(x, zero), zero)
                             && tc.IsDefEq(Ap2(x, Succ(y)),
                                    Expr.MkApp(Expr.Const(Name.Of("Nat", "add"), []), Ap2(x, y), x)),

            //  pow x 0 ≡ 1                pow x (succ y) ≡ mul (pow x y) x
            Primitive.NatPow => Ok(env, Primitive.NatMul)
                             && tc.IsDefEq(Ap2(x, zero), Succ(zero))
                             && tc.IsDefEq(Ap2(x, Succ(y)),
                                    Expr.MkApp(Expr.Const(Name.Of("Nat", "mul"), []), Ap2(x, y), x)),

            //  beq 0 0 ≡ true             beq 0 (succ y) ≡ false
            //  beq (succ x) 0 ≡ false     beq (succ x) (succ y) ≡ beq x y
            Primitive.NatBeq => tc.IsDefEq(Ap2(zero, zero), True())
                             && tc.IsDefEq(Ap2(zero, Succ(y)), False())
                             && tc.IsDefEq(Ap2(Succ(x), zero), False())
                             && tc.IsDefEq(Ap2(Succ(x), Succ(y)), Ap2(x, y)),

            //  ble 0 0 ≡ true             ble 0 (succ y) ≡ true
            //  ble (succ x) 0 ≡ false     ble (succ x) (succ y) ≡ ble x y
            //
            //  Four clauses, not three. Lean's definition matches on both arguments in the zero cases, so
            //  `ble 0 y` with y free does not reduce, and stating it that way made this primitive fail on every
            //  Lean before 4.34 and fall back to unfolding, which is where the olean-compat matrix caught it.
            Primitive.NatBle => tc.IsDefEq(Ap2(zero, zero), True())
                             && tc.IsDefEq(Ap2(zero, Succ(y)), True())
                             && tc.IsDefEq(Ap2(Succ(x), zero), False())
                             && tc.IsDefEq(Ap2(Succ(x), Succ(y)), Ap2(x, y)),

            //  No clause form to check: div, mod and gcd are well-founded recursions and the bitwise operations
            //  recurse on a shifted argument, so an equation over free variables cannot reduce. These are
            //  checked at sampled values instead, which is weaker and is labelled as such by EquationsKnown.
            //  Evaluating one steps its recursion without looking into the termination proof, which may rest on an axiom.
            _ => CheckSamples(env, p, f),
        };

        static Expr True() => Expr.Const(Name.Of("Bool", "true"), []);
        static Expr False() => Expr.Const(Name.Of("Bool", "false"), []);
    }

    /// <summary>
    /// Evaluate the operation <paramref name="f"/> at its samples. This is a test of the definition and not a step in
    /// checking a declaration, so it leaves nothing in a trace: <see cref="TypeChecker.ReplaceAccProofs"/> is not a rule
    /// a replayer knows.
    /// </summary>
    private static bool CheckSamples(Environment env, Primitive p, Expr f)
    {
        using var untraced = new KernelTrace.Scope(null);
        var tc = new TypeChecker(env) { SkipPrimitives = true, ReplaceAccProofs = true };
        return Samples(p).All(t => tc.IsDefEq(Expr.MkApp(f, Expr.NatLit(t.X), Expr.NatLit(t.Y)), Expr.NatLit(t.R)));
    }

    /// <summary>
    /// A string literal is a term of the type named <c>String</c>, and it reduces through the constructor
    /// <see cref="Environment.StringLiteralConstructor"/> applied to a list of characters. Both have to be what
    /// they are named, for the same reason a numeric literal's type does.
    /// </summary>
    private static bool CheckStringLiteralType(Environment env)
    {
        Name str = Name.Of("String");
        if (env.Find(str) is not ConstantInfo sInfo || sInfo is not InductiveInfo ind
            || ind.NumParams != 0 || ind.NumIndices != 0 || ind.LevelParams.Length != 0)
        {
            return false;
        }
        if (env.Find(Name.Of("Char")) is null || env.Find(Name.Of("List")) is null
            || env.Find(Name.Of("Char", "ofNat")) is null
            || env.Find(Name.Of("List", "cons")) is null || env.Find(Name.Of("List", "nil")) is null)
        {
            return false;
        }
        ConstantInfo? ctor = env.Find(env.StringLiteralConstructor);
        if (ctor is null || ctor.LevelParams.Length != 0)
        {
            return false;
        }
        Expr listChar = Expr.App(Expr.Const(Name.Of("List"), [Level.Zero]), Expr.Const(Name.Of("Char"), []));
        if (!SameType(env, ctor.Type, Expr.Arrow(listChar, Expr.Const(str, []))))
        {
            return false;
        }

        // The decisive check, and the one that does not depend on enumerating shapes: build what the kernel would
        // build for a literal and see whether it is a String. This covers Char.ofNat, List.cons and List.nil at
        // once, and covers them as the expansion actually uses them rather than as this file guesses it does.
        try
        {
            var tc = new TypeChecker(env) { SkipPrimitives = true };
            Expr built = Inductive.StringLitToConstructor(env, Expr.StrLit("a"));
            return tc.IsDefEq(tc.Check(built), Expr.Const(str, []));
        }
        catch (KernelException)
        {
            return false;
        }
    }

    // ---- the literals of Lean 4.38 (lean4#16917)
    //
    // The kernel takes `b.1` of a byte array literal to be `Array.mk [UInt8.ofNat b₁, ...]` and `s.1` of a string literal
    // to be the byte array literal of its UTF-8 encoding. The first is harmless once the pieces have their types: the
    // literal is then just another way to write `ByteArray.mk (Array.mk ...)`. The second is not. A string has a second
    // field, a proof that its bytes are valid, and the kernel hands one out with every literal: in a file whose `String`
    // asks for a proof of `False` there, `"a".2` is that proof. So the literal has to be a string the file can actually
    // build. `String.ofList` builds it, and what is checked here is that its bytes are the literal's, by equations over
    // variables for the list and by evaluation for each character.

    private static readonly Expr UInt8 = Expr.Const(Name.Of("UInt8"), []);
    private static readonly Expr CharE = Expr.Const(Name.Of("Char"), []);
    private static readonly Expr NatE = Expr.Const(Nat, []);

    private static Expr ListOf(Expr a) => Expr.App(Expr.Const(Name.Of("List"), [Level.Zero]), a);
    private static Expr ArrayUInt8() => Expr.App(Expr.Const(Name.Of("Array"), [Level.Zero]), UInt8);

    private static bool HasType(Environment env, Expr e, Expr type)
    {
        var tc = new TypeChecker(env) { SkipPrimitives = true, ValidatingLiterals = true };
        return tc.IsDefEq(tc.Check(e, []), type);
    }

    /// <summary>A type with these constructors' worth of shape: closed, no indices, with eta and one constructor.</summary>
    private static bool IsPlainStructure(Environment env, Name n, int numParams) =>
        env.Find(n) is InductiveInfo { NumIndices: 0, IsUnsafe: false, HasEta: true } i && i.NumParams == numParams;

    private static bool CheckByteArrayType(Environment env)
    {
        Name byteArray = NameOf(Primitive.ByteArrayLiteralType);
        if (!env.Flags438 || !Ok(env, Primitive.NatLiteralType) || !IsPlainStructure(env, byteArray, 0) || !IsPlainStructure(env, Name.Of("Array"), 1))
        {
            return false;
        }
        var info = (InductiveInfo)env.Get(byteArray);
        var arrayInfo = (InductiveInfo)env.Get(Name.Of("Array"));
        return info.LevelParams.Length == 0
            && arrayInfo.Ctors[0].Equals(Name.Of("Array", "mk"))
            && env.Find(info.Ctors[0]) is ConstructorInfo { NumFields: 1 }
            && env.Find(arrayInfo.Ctors[0]) is ConstructorInfo { NumFields: 1 }
            && HasType(env, Expr.Const(info.Ctors[0], []), Expr.Arrow(ArrayUInt8(), Expr.ByteArrayType))
            && HasType(env, Inductive.ArrayMkUInt8, Expr.Arrow(ListOf(UInt8), ArrayUInt8()))
            && HasType(env, Inductive.ListNilUInt8, ListOf(UInt8))
            && HasType(env, Inductive.ListConsUInt8, Expr.Arrow(UInt8, Expr.Arrow(ListOf(UInt8), ListOf(UInt8))))
            && HasType(env, Expr.Const(Name.Of("UInt8", "ofNat"), []), Expr.Arrow(NatE, UInt8));
    }

    private static bool CheckByteArrayOp(Environment env, Primitive p)
    {
        Name name = NameOf(p);
        if (env.Find(name) is not DefinitionInfo { Safety: DefinitionSafety.Safe } def || def.LevelParams.Length != 0)
        {
            return false;
        }
        Expr f = Expr.Const(name, []);
        Expr zero = Expr.Const(Name.Of("Nat", "zero"), []);
        Expr Succ(Expr e) => Expr.App(Expr.Const(Name.Of("Nat", "succ"), []), e);
        Expr mk = Expr.Const(((InductiveInfo)env.Get(NameOf(Primitive.ByteArrayLiteralType))).Ctors[0], []);
        Expr Bytes(Expr list) => Expr.App(mk, Expr.App(Inductive.ArrayMkUInt8, list));

        var tc = new TypeChecker(env) { SkipPrimitives = true, ValidatingLiterals = true };
        Expr x = tc.Lctx.MkLocalDecl(Name.Of("x"), UInt8);
        Expr l = tc.Lctx.MkLocalDecl(Name.Of("l"), ListOf(UInt8));
        Expr i = tc.Lctx.MkLocalDecl(Name.Of("i"), NatE);
        Expr nil = Inductive.ListNilUInt8;
        Expr cons = Expr.MkApp(Inductive.ListConsUInt8, x, l);

        if (p == Primitive.ByteArraySize)
        {
            //  size [] ≡ 0                size (x :: l) ≡ succ (size l)
            return SameType(env, def.Type, Expr.Arrow(Expr.ByteArrayType, NatE))
                && tc.IsDefEq(Expr.App(f, Bytes(nil)), zero)
                && tc.IsDefEq(Expr.App(f, Bytes(cons)), Succ(Expr.App(f, Bytes(l))));
        }
        //  get [] i ≡ 0               get (x :: l) (succ i) ≡ get l i
        //  get (UInt8.ofNat n :: l) 0 ≡ n, for each of the 256 bytes
        if (!SameType(env, def.Type, Expr.Arrow(Expr.ByteArrayType, Expr.Arrow(NatE, NatE)))
            || !tc.IsDefEq(Expr.MkApp(f, Bytes(nil), i), zero)
            || !tc.IsDefEq(Expr.MkApp(f, Bytes(cons), Succ(i)), Expr.MkApp(f, Bytes(l), i)))
        {
            return false;
        }
        // Reducing a byte is arithmetic modulo 2^8, so this part may use the arithmetic shortcuts, checked on their own.
        var eval = new TypeChecker(env, tc.Lctx) { ValidatingLiterals = true };
        for (int b = 0; b < 256; b++)
        {
            Expr list = Expr.MkApp(Inductive.ListConsUInt8, Expr.App(Expr.Const(Name.Of("UInt8", "ofNat"), []), Expr.NatLit(b)), l);
            if (!eval.IsDefEq(Expr.MkApp(f, Bytes(list), zero), Expr.NatLit(b)))
            {
                return false;
            }
        }
        return true;
    }

    /// <summary>
    /// <c>String</c> is a structure whose first field is a byte array, and <c>String.ofList cs</c> holds the bytes
    /// <c>String.utf8EncodeChar</c> gives for each character, one after the other. With <see cref="CheckCharEncoding"/>
    /// for its characters, that makes a literal equal to <c>String.ofList</c> of them.
    /// </summary>
    private static bool CheckStringStructure(Environment env)
    {
        Name str = NameOf(Primitive.StringLiteralType);
        if (!Ok(env, Primitive.ByteArrayLiteralType) || !IsPlainStructure(env, str, 0) || env.Get(str).LevelParams.Length != 0)
        {
            return false;
        }
        Expr ofList = Expr.Const(Name.Of("String", "ofList"), []);
        Expr encode = Expr.Const(Name.Of("String", "utf8EncodeChar"), []);
        Expr append = Expr.App(Expr.Const(Name.Of("List", "append"), [Level.Zero]), UInt8);
        Expr listUInt8 = ListOf(UInt8);
        Expr consChar = Expr.App(Expr.Const(Name.Of("List", "cons"), [Level.Zero]), CharE);
        Expr nilChar = Expr.App(Expr.Const(Name.Of("List", "nil"), [Level.Zero]), CharE);
        if (!HasType(env, ofList, Expr.Arrow(ListOf(CharE), Expr.StringType))
            || !HasType(env, encode, Expr.Arrow(CharE, listUInt8))
            || !HasType(env, append, Expr.Arrow(listUInt8, Expr.Arrow(listUInt8, listUInt8)))
            || !HasType(env, consChar, Expr.Arrow(CharE, Expr.Arrow(ListOf(CharE), ListOf(CharE))))
            || !HasType(env, nilChar, ListOf(CharE))
            || !HasType(env, Expr.Const(Name.Of("Char", "ofNat"), []), Expr.Arrow(NatE, CharE)))
        {
            return false;
        }

        var tc = new TypeChecker(env) { SkipPrimitives = true, ValidatingLiterals = true };
        Expr s = tc.Lctx.MkLocalDecl(Name.Of("s"), Expr.StringType);
        if (!tc.IsDefEq(tc.Infer(Expr.Proj(str, 0, s)), Expr.ByteArrayType))
        {
            return false;
        }
        Expr c = tc.Lctx.MkLocalDecl(Name.Of("c"), CharE);
        Expr cs = tc.Lctx.MkLocalDecl(Name.Of("cs"), ListOf(CharE));
        Expr x = tc.Lctx.MkLocalDecl(Name.Of("x"), UInt8);
        Expr l = tc.Lctx.MkLocalDecl(Name.Of("l"), listUInt8);
        Expr r = tc.Lctx.MkLocalDecl(Name.Of("r"), listUInt8);
        Expr nil = Inductive.ListNilUInt8;
        Expr Cons(Expr h, Expr t) => Expr.MkApp(Inductive.ListConsUInt8, h, t);
        Expr Append(Expr a, Expr b) => Expr.MkApp(append, a, b);
        // the list of bytes of `String.ofList cs`: through String, ByteArray and Array, each by its only relevant field
        Expr Data(Expr chars) => Expr.Proj(Name.Of("Array"), 0, Expr.Proj(NameOf(Primitive.ByteArrayLiteralType), 0, Expr.Proj(str, 0, Expr.App(ofList, chars))));

        //  data [] ≡ []               data (c :: cs) ≡ encode c ++ data cs
        //  [] ++ r ≡ r                (x :: l) ++ r ≡ x :: (l ++ r)
        return tc.IsDefEq(Data(nilChar), nil)
            && tc.IsDefEq(Data(Expr.MkApp(consChar, c, cs)), Append(Expr.App(encode, c), Data(cs)))
            && tc.IsDefEq(Append(nil, r), r)
            && tc.IsDefEq(Append(Cons(x, l), r), Cons(x, Append(l, r)));
    }

    /// <summary>The environment's own encoder gives this character the bytes a literal is taken to hold for it.</summary>
    internal static bool CheckCharEncoding(Environment env, int codePoint)
    {
        try
        {
            Span<byte> buffer = stackalloc byte[4];
            int n = new System.Text.Rune(codePoint).EncodeToUtf8(buffer);
            Expr ch = Expr.App(Expr.Const(Name.Of("Char", "ofNat"), []), Expr.NatLit(codePoint));
            return new TypeChecker(env) { ValidatingLiterals = true }
                .IsDefEq(Expr.App(Expr.Const(Name.Of("String", "utf8EncodeChar"), []), ch), Inductive.ByteList(buffer[..n]));
        }
        catch (KernelException)
        {
            return false;
        }
    }

    /// <summary>
    /// Values at which a primitive with no checkable clause form is exercised. This detects a substituted
    /// implementation, which is the attack, but it is a finite sample and not a proof that the constant agrees
    /// with the accelerated path everywhere. <see cref="EquationsKnown"/> reports which primitives got the
    /// stronger check. Points are kept small because they are computed by unfolding the real body.
    /// </summary>
    private static (int X, int Y, int R)[] Samples(Primitive p) => p switch
    {
        //                     x   y   x∘y        including the boundary each definition special-cases
        Primitive.NatDiv => [(17, 5, 3), (5, 17, 0), (12, 3, 4), (7, 1, 7), (9, 0, 0), (0, 4, 0)],
        Primitive.NatMod => [(17, 5, 2), (5, 17, 5), (12, 3, 0), (7, 1, 0), (9, 0, 9), (0, 4, 0)],
        Primitive.NatGcd => [(12, 18, 6), (17, 5, 1), (0, 7, 7), (7, 0, 7), (9, 9, 9)],
        Primitive.NatLand => [(12, 10, 8), (7, 8, 0), (255, 15, 15), (0, 9, 0)],
        Primitive.NatLor => [(12, 10, 14), (7, 8, 15), (0, 9, 9), (5, 5, 5)],
        Primitive.NatXor => [(12, 10, 6), (7, 8, 15), (0, 9, 9), (5, 5, 0)],
        Primitive.NatShiftLeft => [(1, 4, 16), (3, 2, 12), (5, 0, 5), (0, 3, 0)],
        Primitive.NatShiftRight => [(16, 4, 1), (12, 2, 3), (5, 0, 5), (3, 5, 0)],
        _ => [],
    };

    /// <summary>Types are compared up to definitional equality, since a prelude may route one through an alias.</summary>
    private static bool SameType(Environment env, Expr declared, Expr expected)
    {
        try
        {
            return declared.Equals(expected)
                || new TypeChecker(env) { SkipPrimitives = true }.IsDefEq(declared, expected);
        }
        catch (KernelException)
        {
            return false;
        }
    }

    private static bool Ok(Environment env, Primitive p) => env.PrimitiveOk(p);
}
