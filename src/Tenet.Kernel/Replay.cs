namespace Tenet.Kernel;

/// <summary>
/// Re-checking constants that already carry the kernel's derived metadata (as found in exports and <c>.olean</c>
/// files): the constants are grouped into units, each unit is re-derived from what Lean's elaborator would have given
/// the kernel, and the result is compared field by field with what was stored.
/// </summary>
public static class Replay
{
    /// <summary>A checkable unit: one constant, an inductive block (types, constructors, recursors), or the quotient block.</summary>
    public sealed class Unit
    {
        public Name Name { get; }
        public string Kind { get; }
        public IReadOnlyList<ConstantInfo> Constants { get; }
        public Unit(Name name, string kind, IReadOnlyList<ConstantInfo> constants)
        {
            Name = name;
            Kind = kind;
            Constants = constants;
        }
        public IEnumerable<Name> Names => Constants.Select(c => c.Name);

        /// <summary>
        /// True when this unit is a helper of Lean's old code generator (present up to about Lean 4.20, gone since).
        /// Those helpers reference constants such as <c>_neutral</c> that the generator added straight to the kernel
        /// environment without storing them, so they cannot be checked from module data by any kernel. Lean's own
        /// <c>Environment.replay</c> never meets them because it skips every unsafe constant; Tenet checks unsafe
        /// constants, so it has to recognize these by name, exactly as Lean's <c>looksLikeOldCodegenName</c> does.
        /// </summary>
        public bool IsOldCodegenHelper => Constants.Any(c => LooksLikeOldCodegenName(c.Name));
    }

    /// <summary>Lean's <c>looksLikeOldCodegenName</c>: a helper the old code generator emitted.</summary>
    public static bool LooksLikeOldCodegenName(Name n) =>
        n.LastString is string s && (s.StartsWith("_cstage", StringComparison.Ordinal)
                                     || s.StartsWith("_spec_", StringComparison.Ordinal)
                                     || s.StartsWith("_elambda", StringComparison.Ordinal));

    /// <summary>
    /// Group constants into units. Constructors and recursors join the block of their inductive type; the four quotient
    /// constants form one unit; everything else is a unit of its own. Order follows the first constant of each unit.
    /// </summary>
    public static List<Unit> GroupUnits(IEnumerable<ConstantInfo> constants)
    {
        var all = constants.ToList();
        var byName = new Dictionary<Name, ConstantInfo>();
        foreach (ConstantInfo c in all)
        {
            byName[c.Name] = c;
        }
        var units = new List<Unit>();
        var done = new HashSet<Name>();
        List<ConstantInfo>? quot = null;
        foreach (ConstantInfo c in all)
        {
            if (done.Contains(c.Name))
            {
                continue;
            }
            switch (c)
            {
                case QuotInfo:
                    quot ??= new List<ConstantInfo>();
                    quot.Add(c);
                    done.Add(c.Name);
                    if (quot.Count == 1)
                    {
                        units.Add(new Unit(Quot.QuotName, "quot", quot));
                    }
                    break;
                case InductiveInfo ind:
                    {
                        var members = new List<ConstantInfo>();
                        foreach (Name t in ind.All)
                        {
                            if (byName.TryGetValue(t, out ConstantInfo? tc) && tc is InductiveInfo ti)
                            {
                                members.Add(ti);
                                done.Add(t);
                                foreach (Name ctor in ti.Ctors)
                                {
                                    if (byName.TryGetValue(ctor, out ConstantInfo? cc) && cc is ConstructorInfo)
                                    {
                                        members.Add(cc);
                                        done.Add(ctor);
                                    }
                                }
                            }
                        }
                        foreach (ConstantInfo r in all)
                        {
                            if (r is RecursorInfo rec && !done.Contains(r.Name) && Name.ListEquals(rec.All, ind.All))
                            {
                                members.Add(rec);
                                done.Add(rec.Name);
                            }
                        }
                        units.Add(new Unit(ind.All.Length > 0 ? ind.All[0] : ind.Name, "inductive", members));
                        break;
                    }
                case DefinitionInfo { Safety: not DefinitionSafety.Safe } def:
                    {
                        // Lean adds unsafe and partial definitions as a mutual block (they may refer to themselves);
                        // replay the block the same way so the kernel sees them under the right safety level.
                        var members = new List<ConstantInfo>();
                        foreach (Name n in def.All.Length > 0 ? def.All : [def.Name])
                        {
                            if (byName.TryGetValue(n, out ConstantInfo? mc) && mc is DefinitionInfo md && md.Safety == def.Safety && !done.Contains(n))
                            {
                                members.Add(md);
                                done.Add(n);
                            }
                        }
                        if (!done.Contains(def.Name))
                        {
                            members.Add(def);
                            done.Add(def.Name);
                        }
                        units.Add(new Unit(members[0].Name, "mutual def", members));
                        break;
                    }
                case ConstructorInfo or RecursorInfo:
                    // reached before its inductive type: defer until the type shows up, or emit alone if it never does
                    if (!byName.ContainsKey(c is ConstructorInfo ctor2 ? ctor2.Induct : ((RecursorInfo)c).All.FirstOrDefault() ?? Name.Anonymous))
                    {
                        units.Add(new Unit(c.Name, c.KindName, [c]));
                        done.Add(c.Name);
                    }
                    break;
                default:
                    units.Add(new Unit(c.Name, c.KindName, [c]));
                    done.Add(c.Name);
                    break;
            }
        }
        // constructors/recursors whose type appeared later in the list were skipped above; they were added with the type
        foreach (ConstantInfo c in all)
        {
            if (!done.Contains(c.Name))
            {
                units.Add(new Unit(c.Name, c.KindName, [c]));
                done.Add(c.Name);
            }
        }
        return units;
    }

    /// <summary>The declaration Lean's elaborator handed to the kernel for this block: types and constructors only.</summary>
    public static InductiveDecl ToInductiveDecl(IReadOnlyList<ConstantInfo> block)
    {
        var types = block.OfType<InductiveInfo>().ToList();
        if (types.Count == 0)
        {
            throw new KernelException("inductive block has no types");
        }
        var ctors = block.OfType<ConstructorInfo>().ToDictionary(c => c.Name);
        var decls = new InductiveType[types.Count];
        for (int i = 0; i < types.Count; i++)
        {
            InductiveInfo t = types[i];
            var cs = new Constructor[t.Ctors.Length];
            for (int j = 0; j < cs.Length; j++)
            {
                if (!ctors.TryGetValue(t.Ctors[j], out ConstructorInfo? c))
                {
                    throw new KernelException($"inductive '{t.Name}' lists constructor '{t.Ctors[j]}' but the block does not define it");
                }
                cs[j] = new Constructor(c.Name, c.Type);
            }
            decls[i] = new InductiveType(t.Name, t.Type, cs) { Flags = t.Flags };
        }
        return new InductiveDecl(types[0].LevelParams, types[0].NumParams, decls, types[0].IsUnsafe);
    }

    /// <summary>
    /// Check one unit against <paramref name="env"/>. When <paramref name="installed"/> is true the unit's constants are
    /// already present (unchecked) and blocks are re-derived in a child environment that hides them; otherwise the
    /// unit is added to <paramref name="env"/>.
    /// </summary>
    public static void CheckUnit(Environment env, Unit unit, bool installed, bool compare = true)
    {
        switch (unit.Kind)
        {
            case "quot":
                {
                    Environment target = installed ? env.CreateChild(unit.Names) : env;
                    target.Add(new QuotDecl());
                    foreach (ConstantInfo q in unit.Constants)
                    {
                        Compare(q, target.Get(q.Name));
                    }
                    break;
                }
            case "inductive":
                {
                    Environment target = installed ? env.CreateChild(unit.Names) : env;
                    target.Add(ToInductiveDecl(unit.Constants));
                    if (compare)
                    {
                        foreach (ConstantInfo c in unit.Constants)
                        {
                            Compare(c, target.Get(c.Name));
                        }
                    }
                    break;
                }
            case "mutual def":
                {
                    var block = new MutualDefinitionDecl(unit.Constants.Cast<DefinitionInfo>()
                        .Select(d => new DefinitionDecl(d.Name, d.LevelParams, d.Type, d.Value, d.Hints, d.Safety, d.All)).ToArray());
                    if (installed)
                    {
                        env.Validate(block);
                    }
                    else
                    {
                        env.Add(block);
                    }
                    break;
                }
            default:
                {
                    Declaration d = ToDeclaration(unit.Constants[0]);
                    if (installed)
                    {
                        env.Validate(d);
                    }
                    else
                    {
                        env.Add(d);
                    }
                    break;
                }
        }
    }

    /// <summary>The declaration a stand-alone constant came from.</summary>
    public static Declaration ToDeclaration(ConstantInfo c) => c switch
    {
        AxiomInfo a => new AxiomDecl(a.Name, a.LevelParams, a.Type, a.IsUnsafe),
        DefinitionInfo d => new DefinitionDecl(d.Name, d.LevelParams, d.Type, d.Value, d.Hints, d.Safety, d.All),
        TheoremInfo t => new TheoremDecl(t.Name, t.LevelParams, t.Type, t.Value, t.All),
        OpaqueInfo o => new OpaqueDecl(o.Name, o.LevelParams, o.Type, o.OpaqueValue, o.IsUnsafe, o.All),
        ConstructorInfo => throw new KernelException($"constructor '{c.Name}' without its inductive type"),
        RecursorInfo => throw new KernelException($"recursor '{c.Name}' without its inductive type"),
        _ => throw new KernelException($"cannot replay '{c.Name}' ({c.KindName}) on its own"),
    };

    /// <summary>
    /// Every field of two versions of the same constant, compared, or null when they agree. Unlike
    /// <see cref="Compare"/> this also compares values, reducibility hints and safety, because it is meant for
    /// checking one *reading* of a constant against another rather than a derived constant against a stored one.
    /// </summary>
    public static string? Difference(ConstantInfo a, ConstantInfo b)
    {
        if (a.KindName != b.KindName)
        {
            return $"kind: {a.KindName} vs {b.KindName}";
        }
        if (!Name.ListEquals(a.LevelParams, b.LevelParams))
        {
            return $"universe parameters: {Fmt(a.LevelParams)} vs {Fmt(b.LevelParams)}";
        }
        string d = ExprOps.FirstDifference(a.Type, b.Type);
        if (d != "(equal)")
        {
            return "type" + d;
        }
        if ((a.Value is null) != (b.Value is null))
        {
            return "one has a value and the other does not";
        }
        if (a.Value is not null && b.Value is not null)
        {
            d = ExprOps.FirstDifference(a.Value, b.Value);
            if (d != "(equal)")
            {
                return "value" + d;
            }
        }
        switch (a)
        {
            case DefinitionInfo x when b is DefinitionInfo y:
                if (!Equals(x.Hints, y.Hints))
                {
                    return $"reducibility hints: {x.Hints} vs {y.Hints}";
                }
                if (x.Safety != y.Safety)
                {
                    return $"safety: {x.Safety} vs {y.Safety}";
                }
                break;
            case InductiveInfo x when b is InductiveInfo y:
                if ((x.NumParams, x.NumIndices, x.NumNested, x.IsRec, x.IsUnsafe, x.IsReflexive, x.Flags)
                    != (y.NumParams, y.NumIndices, y.NumNested, y.IsRec, y.IsUnsafe, y.IsReflexive, y.Flags))
                {
                    return "inductive metadata differs";
                }
                if (!Name.ListEquals(x.All, y.All) || !Name.ListEquals(x.Ctors, y.Ctors))
                {
                    return "inductive block members or constructors differ";
                }
                break;
            case ConstructorInfo x when b is ConstructorInfo y:
                if (!x.Induct.Equals(y.Induct) || (x.Cidx, x.NumParams, x.NumFields, x.IsUnsafe) != (y.Cidx, y.NumParams, y.NumFields, y.IsUnsafe))
                {
                    return "constructor metadata differs";
                }
                break;
            case RecursorInfo x when b is RecursorInfo y:
                if ((x.NumParams, x.NumIndices, x.NumMotives, x.NumMinors, x.K, x.IsUnsafe)
                    != (y.NumParams, y.NumIndices, y.NumMotives, y.NumMinors, y.K, y.IsUnsafe))
                {
                    return "recursor metadata differs";
                }
                if (!Name.ListEquals(x.All, y.All) || x.Rules.Length != y.Rules.Length)
                {
                    return "recursor block members or rule count differ";
                }
                for (int i = 0; i < x.Rules.Length; i++)
                {
                    if (!x.Rules[i].Ctor.Equals(y.Rules[i].Ctor) || x.Rules[i].NumFields != y.Rules[i].NumFields)
                    {
                        return $"rule {i} header differs";
                    }
                    d = ExprOps.FirstDifference(x.Rules[i].Rhs, y.Rules[i].Rhs);
                    if (d != "(equal)")
                    {
                        return $"rule {i} rhs" + d;
                    }
                }
                break;
        }
        return null;
    }

    /// <summary>Every stored field must agree with what the kernel derived.</summary>
    public static void Compare(ConstantInfo stored, ConstantInfo derived)
    {
        Name n = stored.Name;
        Require(stored.KindName == derived.KindName, n, "kind", stored.KindName, derived.KindName);
        Require(Name.ListEquals(stored.LevelParams, derived.LevelParams), n, "universe parameters", Fmt(stored.LevelParams), Fmt(derived.LevelParams));
        Require(stored.Type.Equals(derived.Type), n, "type", stored.Type, derived.Type);
        switch (stored)
        {
            case QuotInfo q:
                Require(q.Kind == ((QuotInfo)derived).Kind, n, "quotient kind", q.Kind, ((QuotInfo)derived).Kind);
                break;
            case InductiveInfo t:
                {
                    var k = (InductiveInfo)derived;
                    Require(k.NumParams == t.NumParams, n, "numParams", t.NumParams, k.NumParams);
                    Require(k.NumIndices == t.NumIndices, n, "numIndices", t.NumIndices, k.NumIndices);
                    Require(Name.ListEquals(k.All, t.All), n, "all", Fmt(t.All), Fmt(k.All));
                    Require(Name.ListEquals(k.Ctors, t.Ctors), n, "ctors", Fmt(t.Ctors), Fmt(k.Ctors));
                    Require(k.NumNested == t.NumNested, n, "numNested", t.NumNested, k.NumNested);
                    Require(k.IsRec == t.IsRec, n, "isRec", t.IsRec, k.IsRec);
                    Require(k.IsUnsafe == t.IsUnsafe, n, "isUnsafe", t.IsUnsafe, k.IsUnsafe);
                    Require(k.IsReflexive == t.IsReflexive, n, "isReflexive", t.IsReflexive, k.IsReflexive);
                    Require(k.Flags == t.Flags, n, "features", t.Flags?.ToString() ?? "none", k.Flags?.ToString() ?? "none");
                    break;
                }
            case ConstructorInfo c:
                {
                    var k = (ConstructorInfo)derived;
                    Require(k.Induct.Equals(c.Induct), n, "induct", c.Induct, k.Induct);
                    Require(k.Cidx == c.Cidx, n, "cidx", c.Cidx, k.Cidx);
                    Require(k.NumParams == c.NumParams, n, "numParams", c.NumParams, k.NumParams);
                    Require(k.NumFields == c.NumFields, n, "numFields", c.NumFields, k.NumFields);
                    Require(k.IsUnsafe == c.IsUnsafe, n, "isUnsafe", c.IsUnsafe, k.IsUnsafe);
                    break;
                }
            case RecursorInfo r:
                {
                    var k = (RecursorInfo)derived;
                    Require(Name.ListEquals(k.All, r.All), n, "all", Fmt(r.All), Fmt(k.All));
                    Require(k.NumParams == r.NumParams, n, "numParams", r.NumParams, k.NumParams);
                    Require(k.NumIndices == r.NumIndices, n, "numIndices", r.NumIndices, k.NumIndices);
                    Require(k.NumMotives == r.NumMotives, n, "numMotives", r.NumMotives, k.NumMotives);
                    Require(k.NumMinors == r.NumMinors, n, "numMinors", r.NumMinors, k.NumMinors);
                    Require(k.K == r.K, n, "k", r.K, k.K);
                    Require(k.IsUnsafe == r.IsUnsafe, n, "isUnsafe", r.IsUnsafe, k.IsUnsafe);
                    Require(k.Rules.Length == r.Rules.Length, n, "number of rules", r.Rules.Length, k.Rules.Length);
                    for (int i = 0; i < r.Rules.Length; i++)
                    {
                        Require(k.Rules[i].Ctor.Equals(r.Rules[i].Ctor), n, $"rule {i} constructor", r.Rules[i].Ctor, k.Rules[i].Ctor);
                        Require(k.Rules[i].NumFields == r.Rules[i].NumFields, n, $"rule {i} nfields", r.Rules[i].NumFields, k.Rules[i].NumFields);
                        Require(k.Rules[i].Rhs.Equals(r.Rules[i].Rhs), n, $"rule {i} rhs", r.Rules[i].Rhs, k.Rules[i].Rhs);
                    }
                    break;
                }
        }
    }

    private static void Require(bool ok, Name name, string field, object stored, object derived)
    {
        if (!ok)
        {
            throw new KernelException($"'{name}': stored {field} does not match the kernel's\n  stored: {stored}\n  kernel: {derived}");
        }
    }

    private static string Fmt(Name[] ns) => "[" + string.Join(", ", ns.Select(n => n.ToString())) + "]";

    /// <summary>Every constant name referenced by the constant's type, value, and rules.</summary>
    /// <summary>
    /// A shortest chain of constants from <paramref name="start"/> to <paramref name="target"/>, each step using the
    /// next, or null when none exists. Answers "why does this rest on that", which an axiom list alone cannot: the
    /// list names the assumption, the chain names the lemma that brought it in.
    /// </summary>
    public static List<Name>? PathTo(Func<Name, ConstantInfo?> find, Name start, Name target)
    {
        if (start.Equals(target))
        {
            return [start];
        }
        var cameFrom = new Dictionary<Name, Name>();
        var seen = new HashSet<Name> { start };
        var queue = new Queue<Name>();
        queue.Enqueue(start);
        while (queue.Count > 0)
        {
            Name cur = queue.Dequeue();
            if (find(cur) is not ConstantInfo ci)
            {
                continue;
            }
            foreach (Name next in UsedConstants(ci).OrderBy(n => n.ToString(), StringComparer.Ordinal))
            {
                if (!seen.Add(next))
                {
                    continue;
                }
                cameFrom[next] = cur;
                if (next.Equals(target))
                {
                    var path = new List<Name> { next };
                    for (Name at = cur; ; at = cameFrom[at])
                    {
                        path.Add(at);
                        if (at.Equals(start))
                        {
                            break;
                        }
                    }
                    path.Reverse();
                    return path;
                }
                queue.Enqueue(next);
            }
        }
        return null;
    }

    /// <summary>
    /// Which declarations in <paramref name="scope"/> transitively depend on <paramref name="axiom"/>.
    /// Only edges inside the scope are followed. That is sound when the scope is everything a project defines and
    /// the axiom is one the project introduces, because imports form a one-way graph: a library constant cannot
    /// reference a constant of the project that imports it, so no path can leave the scope and come back.
    /// </summary>
    public static HashSet<Name> DependentsOf(Name axiom, IReadOnlyCollection<ConstantInfo> scope)
    {
        var names = new HashSet<Name>(scope.Select(c => c.Name));
        var users = new Dictionary<Name, List<Name>>();
        var work = new Queue<Name>();
        var hit = new HashSet<Name>();
        foreach (ConstantInfo c in scope)
        {
            foreach (Name u in UsedConstants(c))
            {
                if (u.Equals(axiom))
                {
                    if (hit.Add(c.Name))
                    {
                        work.Enqueue(c.Name);
                    }
                }
                else if (names.Contains(u))
                {
                    if (!users.TryGetValue(u, out List<Name>? list))
                    {
                        users[u] = list = new List<Name>();
                    }
                    list.Add(c.Name);
                }
            }
        }
        while (work.Count > 0)
        {
            Name n = work.Dequeue();
            if (!users.TryGetValue(n, out List<Name>? ups))
            {
                continue;
            }
            foreach (Name up in ups)
            {
                if (hit.Add(up))
                {
                    work.Enqueue(up);
                }
            }
        }
        return hit;
    }

    /// <summary>
    /// The axioms a declaration depends on, transitively, as Lean's <c>#print axioms</c> reports them, together with
    /// the number of constants reached. A proof resting on nothing but <c>propext</c>, <c>Classical.choice</c> and
    /// <c>Quot.sound</c> is complete in Lean's logic; <c>sorryAx</c> marks a hole. Constants the lookup cannot find
    /// are passed over, so the caller should check the declaration first.
    ///
    /// Every way of being wrong here that matters is a way of reporting too few. This is the command that decides
    /// whether a project has holes in it, and an under-report reads exactly like a clean proof. Two under-reports
    /// were live in this function until a fixture that compares it against Lean case by case caught them: an axiom
    /// reachable only through a constructor's field type was invisible, so a structure whose field rested on
    /// <c>sorry</c> came back with no axioms at all, and an axiom stated in terms of another one hid the second.
    ///
    /// So the out-edges follow Lean's <c>CollectAxioms.collect</c> case for case; see <see cref="AxiomEdges"/>.
    ///
    /// The traversal keeps one accumulator and one <c>seen</c> set for the whole walk and caches nothing per
    /// constant. That is what makes it immune to leanprover/lean4#15226, where Lean's own per-constant cache cannot
    /// tell an in-progress sentinel from a finished answer, and an inductive read from an importing module comes
    /// back with fewer axioms than the same inductive read from the module that defines it.
    /// </summary>
    public static (SortedSet<Name> Axioms, long Visited) AxiomsOf(Func<Name, ConstantInfo?> find, Name start) => AxiomsOf(find, [start]);

    /// <summary>The axioms any of <paramref name="starts"/> depends on, in one walk.</summary>
    public static (SortedSet<Name> Axioms, long Visited) AxiomsOf(Func<Name, ConstantInfo?> find, IEnumerable<Name> starts)
    {
        var axioms = new SortedSet<Name>();
        var seen = new HashSet<Name>();
        var todo = new Stack<Name>(starts);
        long visited = 0;
        while (todo.Count > 0)
        {
            Name cur = todo.Pop();
            if (!seen.Add(cur))
            {
                continue;
            }
            ConstantInfo? c = find(cur);
            if (c is null)
            {
                continue;
            }
            visited++;
            if (c is AxiomInfo)
            {
                axioms.Add(cur);
            }
            foreach (Name u in AxiomEdges(c))
            {
                todo.Push(u);
            }
        }
        return (axioms, visited);
    }

    /// <summary>
    /// What one constant reaches while axioms are being collected, mirroring Lean's <c>CollectAxioms.collect</c>.
    ///
    /// This is deliberately not <see cref="UsedConstants"/>, in both directions. An inductive names its
    /// constructors directly rather than waiting to find them inside an expression, because it never mentions them
    /// in its own type. A recursor reaches its type and not the right-hand sides of its rules, which is narrower
    /// than <c>UsedConstants</c> and is Lean's choice; nothing is lost by it, because a rule's right-hand side is
    /// built out of the inductive's own constructors and those are reached through the inductive. The quotient
    /// primitives reach nothing, being given rather than derived, which does not stop <c>Quot.sound</c> reporting:
    /// it is an axiom in its own right and is recorded as one.
    /// </summary>
    private static HashSet<Name> AxiomEdges(ConstantInfo c)
    {
        var used = new HashSet<Name>();
        if (c is QuotInfo)
        {
            return used;
        }
        void Visit(Expr e) => ExprOps.ForEach(e, (t, _) =>
        {
            if (t is ConstExpr k)
            {
                used.Add(k.Name);
            }
            return true;
        });
        Visit(c.Type);
        if (c.Value is Expr v)
        {
            Visit(v);
        }
        if (c is OpaqueInfo o)
        {
            Visit(o.OpaqueValue);
        }
        if (c is InductiveInfo ind)
        {
            foreach (Name ctor in ind.Ctors)
            {
                used.Add(ctor);
            }
        }
        return used;
    }

    public static HashSet<Name> UsedConstants(ConstantInfo c)
    {
        var used = new HashSet<Name>();
        void Visit(Expr e) => ExprOps.ForEach(e, (t, _) =>
        {
            if (t is ConstExpr k)
            {
                used.Add(k.Name);
            }
            return true;
        });
        Visit(c.Type);
        if (c.Value is Expr v)
        {
            Visit(v);
        }
        if (c is OpaqueInfo o)
        {
            Visit(o.OpaqueValue);
        }
        if (c is InductiveInfo ind)
        {
            // An inductive depends on its constructors. An axiom used only in a field type is reachable no other
            // way, so without this edge `why` cannot explain a dependency that `axioms` reports and the dependents
            // walk behind `audit` misses the types that carry a hole. Lean's collectAxioms makes the same edge.
            // It costs the olean checker's ordering nothing: an inductive and its constructors are one unit there,
            // and only edges that leave a unit are looked at.
            foreach (Name ctor in ind.Ctors)
            {
                used.Add(ctor);
            }
        }
        if (c is RecursorInfo r)
        {
            foreach (RecursorRule rule in r.Rules)
            {
                Visit(rule.Rhs);
            }
        }
        return used;
    }
}
