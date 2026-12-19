/-
Writes `Literals.olean`: a module of format 5 with no imports that holds three numbers and a byte array, small enough to
damage by hand. `lean --run WriteLiterals.lean Literals.olean`
-/
import Lean
open Lean

def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "usage: WriteLiterals <out.olean>")
  let nat := .const `Nat []
  let bytes := .const `ByteArray []
  let ax n : Declaration := .axiomDecl { name := n, levelParams := [], type := .sort 1, isUnsafe := false }
  let defn n t v : Declaration :=
    .defnDecl { name := n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe }
  let mut env ← mkEmptyEnvironment
  for d in [ax `Nat, ax `ByteArray,
      defn `small nat (.lit (.natVal (2 ^ 63 - 1))),
      defn `oneDigit nat (.lit (.natVal (2 ^ 63))),
      defn `threeDigits nat (.lit (.natVal (2 ^ 128 + 0x0102030405060708))),
      defn `bytes bytes (.lit (.byteArrayVal ⟨#[1, 2, 3]⟩))] do
    match env.addDeclCore 0 0 d (cancelTk? := none) (doCheck := false) with
    | .ok e => env := e
    | .error _ => throw (IO.userError "addDecl")
  writeModule env out
