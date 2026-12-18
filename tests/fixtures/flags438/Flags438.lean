/-
Declarations whose verdict depends on the kernel rules Lean 4.38 introduced.
-/
import Lean

namespace Flags438

/-- Close `a = b` with `Eq.refl a` and leave it to the kernel to agree, for equalities the elaborator does not see. -/
elab "kernel_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, a, _) := (← g.getType).eq? | throwError "not an equality"
  g.assign (← Lean.Meta.mkEqRefl a)

-- literals: the byte array behind a string, and the two accelerated operations
theorem strBytes : "aé€😀".toByteArray.size = 10 := rfl
theorem strByte : "aé".toByteArray.getAsNat! 1 = 195 := rfl
theorem strPastEnd : "a".toByteArray.getAsNat! 7 = 0 := rfl
theorem strEta (h) : "ab" = String.ofByteArray "ab".toByteArray h := rfl
theorem strOfList : "añ" = String.ofList ['a', 'ñ'] := rfl
theorem strEmpty : "" = String.ofList [] := rfl
theorem strSymbolic (c : Char) (l : List Char) :
    (String.ofList (c :: l)).toByteArray = ⟨⟨String.utf8EncodeChar c ++ (l.flatMap String.utf8EncodeChar)⟩⟩ := rfl

-- unit-like types: fields that are proofs, nested unit-like fields, functions into one
structure Marker (p : Prop) : Type where
  proof : p
structure Two (p q : Prop) : Type where
  left : Marker p
  right : PUnit
theorem unitLikeFields (p q : Prop) (a b : Two p q) : a = b := by kernel_rfl
theorem unitLikeFunction (p : Prop) (f g : Nat → Marker p) : f = g := by kernel_rfl

-- a partially applied recursor of a structure is expanded
theorem recEta {α β : Type} {γ : Type} (f : α → β → γ) :
    @Prod.rec α β (fun _ => γ) f = fun p => f p.1 p.2 := by kernel_rfl
theorem recEtaK {α : Type} {a : α} (x : Nat) :
    (@Eq.rec α a (fun _ _ => Nat) x a) = fun _ => x := by kernel_rfl

theorem recEtaVar {α β γ : Type} (g : α × β → γ) :
    @Prod.rec α β (fun _ => γ) (fun a b => g (a, b)) = g := by kernel_rfl

/-- A byte array literal, which no syntax produces yet. -/
elab "bytes!" : term => return .lit (.byteArrayVal ⟨#[0, 127, 128, 255]⟩)
def bytes : ByteArray := bytes!
theorem bytesData : bytes = ⟨#[0, 127, 128, 255]⟩ := by kernel_rfl
theorem bytesSize : bytes.size = 4 := by kernel_rfl
theorem bytesGet : bytes.getAsNat! 3 = 255 := by kernel_rfl

-- universe levels, decided completely
universe u v w
def levelAbsorb (α : Sort (max 1 (imax u v))) : Sort (max 1 (max v (imax u v))) := α
theorem levelSplit : Sort (imax u (max v w)) = Sort (max (imax u v) (imax u w)) := rfl
theorem levelImax : Sort (max v (imax 2 v)) = Sort (imax 2 v) := rfl

-- types of every kind: the features each declares are in the export
inductive Enum | a | b | c
inductive Tree (α : Type u) | leaf | node (l : Tree α) (x : α) (r : Tree α)
inductive Rose (α : Type u) | mk (x : α) (kids : List (Rose α))
structure Sub (α : Type u) (p : α → Prop) where
  val : α
  property : p val
inductive Ex {α : Sort u} (p : α → Prop) : Prop | intro (w : α) (h : p w)
structure Both (a b : Prop) : Prop where
  left : a
  right : b
mutual
inductive Even : Nat → Prop | zero : Even 0 | succ : Odd n → Even (n+1)
inductive Odd : Nat → Prop | succ : Even n → Odd (n+1)
end
inductive Vec (α : Type u) : Nat → Type u | nil : Vec α 0 | cons : α → Vec α n → Vec α (n+1)
inductive Wide (α : Sort u) : Sort (max 1 u) | mk (x : α)
inductive NestK : Type | mk (x : Σ _ : Nat, Array NestK) | stop
def bothEta (a b : Prop) (h : Both a b) (P : Both a b → Type) (x : P h) : P ⟨h.left, h.right⟩ := x
def quotOfProp (p : Prop) (r : p → p → Prop) : Type := Quot r

end Flags438
