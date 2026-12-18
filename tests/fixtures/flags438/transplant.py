"""Move one namespace of an export to the root and put literals where the axioms named after them are used.
usage: transplant.py <namespace> < in.ndjson > out.ndjson"""
import json, sys

ns = sys.argv[1]
lines = [json.loads(l) for l in sys.stdin]
dump = lambda o: json.dumps(o, separators=(",", ":"), ensure_ascii=False)
prefix = next(r["in"] for r in lines if "in" in r and r.get("str") == {"pre": 0, "str": ns})
kinds = {"nat": "natVal", "str": "strVal", "bytes": "byteArrayVal"}
literal = {}
for r in lines:
    if "in" in r and "str" in r and r["str"]["pre"] == prefix:
        r["str"]["pre"] = 0
        kind, _, value = r["str"]["str"].partition(":")
        if kind in kinds and value:
            literal[r["in"]] = {kinds[kind]: value}
for r in lines:
    if "axiom" in r and r["axiom"]["name"] in literal:
        continue
    if "const" in r and r["const"]["name"] in literal:
        r = {**literal[r["const"]["name"]], "ie": r["ie"]}
    print(dump(r))
