# The Lean 4.38 kernel rules

Lean 4.38.0-rc1 changed its kernel and both file formats (`LeanVersion.KernelHasFlags438`): an inductive type declares
what it may do and the kernel checks the claim (lean4#16595, #13851), a string literal is its UTF-8 bytes and a byte
array has literals of its own (#16917), universe levels are compared completely, recursors of types with eta are
expanded (#15374), more types have only one element (#15372), and `Quot` no longer lives in `Prop`.

| File | What it is |
| --- | --- |
| `flags438.ndjson` | Written by Lean 4.38.0-rc1 from `Flags438.lean`, unedited. Lean's kernel and Tenet both accept all 343 declarations. |
| `honest-literals.ndjson` | The `Honest` namespace of `Literals438.lean`, moved to the root by `transplant.py`: a prelude of 28 declarations whose `String.ofList` encodes ASCII correctly and nothing else. Tenet accepts `"ab"` in it and refuses `"é"`. Lean's kernel, which assumes the official prelude, accepts both. |
| `Literals.olean` | Written by Lean 4.38.0-rc1 with `WriteLiterals.lean`: a module of format 5 with three numbers and a byte array, small enough for `Flags438Tests` to damage by hand. |

`../invalid/bytearray-operations.ndjson` and `../invalid/string-invariant.ndjson` are the `Size` and `Str` namespaces of
`Literals438.lean`. Each proves `False` from a prelude that lies, and Lean's kernel accepts each.

To regenerate, with the binaries of Lean 4.38.0-rc1 on the path:

```bash
lean -o Flags438.olean Flags438.lean
LEAN_PATH=. leanexport Flags438 -- $(grep -oE '^(theorem|def|inductive|structure) [A-Za-z]+' Flags438.lean | awk '{print "Flags438."$2}') > flags438.ndjson
lean --run WriteLiterals.lean Literals.olean
lean -o Literals438.olean Literals438.lean
export_ns() { ns=$1; shift; LEAN_PATH=. leanexport Literals438 -- $(for n in "$@"; do echo "$ns.$n"; done) | python3 transplant.py $ns; }
export_ns Honest String.ofList String.utf8EncodeChar ByteArray.size 'ByteArray.getAsNat!' asIfOfList sizeOfString sizeOfBytes byte ascii notAscii > honest-literals.ndjson
export_ns Size UInt8.ofNat sizeBoom getBoom > ../invalid/bytearray-operations.ndjson
export_ns Str String.ofList String.utf8EncodeChar List.append Char.ofNat boom > ../invalid/string-invariant.ndjson
```
