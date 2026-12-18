/-
Small stand-ins for the part of the prelude that string and byte array literals rest on (lean4#16917). `transplant.py`
moves a namespace of this file to the root, where its `String` is *the* `String`, and puts a literal where each axiom
named after one is used. The kernel that compiles this file checks nothing, since a term such as `boom` only has its
type once the literals are in place.

  Honest   the pieces do what their names say, for ASCII
  Size     `ByteArray.size` and `ByteArray.getAsNat!` are constantly zero
  Str      `String` is the empty byte array with a proof of it, and `String.ofList` says so
-/
import Lean
set_option autoImplicit false
set_option debug.skipKernelTC true
set_option linter.all false
universe u

/-- Elaborate a term without asking whether it has the expected type. -/
elab "as_is% " e:term : term => do
  let e ← Lean.Elab.Term.elabTerm e none
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  Lean.instantiateMVars e
elab "raw_exact " e:term : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let e ← Lean.Elab.Term.elabTermAndSynthesize e none
    g.assign e
noncomputable section

namespace Honest

inductive False : Prop
inductive True : Prop | intro
inductive Nat : Type | zero | succ (n : Nat)
inductive Eq {α : Sort u} (a : α) : α → Prop | refl : Eq a a
inductive List (α : Type u) : Type u | nil : List α | cons (head : α) (tail : List α) : List α
inductive Array (α : Type u) : Type u | mk (toList : List α) : Array α
def Array.toList {α : Type u} (a : Array α) : List α := Array.rec (fun l => l) a
inductive UInt8 : Type | mk (n : Nat)
def UInt8.ofNat (n : Nat) : UInt8 := UInt8.mk n
def UInt8.toNat (b : UInt8) : Nat := UInt8.rec (fun n => n) b
inductive ByteArray : Type | mk (data : Array UInt8)
def ByteArray.data (b : ByteArray) : Array UInt8 := ByteArray.rec (fun d => d) b
inductive Char : Type | mk (n : Nat)
def Char.ofNat (n : Nat) : Char := Char.mk n
def Char.val (c : Char) : Nat := Char.rec (fun n => n) c
def List.append {α : Type u} (a b : List α) : List α := List.rec b (fun x _ r => List.cons x r) a
/-- Right for ASCII and for nothing else. -/
def String.utf8EncodeChar (c : Char) : List UInt8 := List.cons (UInt8.ofNat (Char.val c)) List.nil
def encode (l : List Char) : List UInt8 := List.rec List.nil (fun c _ r => List.append (String.utf8EncodeChar c) r) l
def empty : ByteArray := ByteArray.mk (Array.mk List.nil)
def isEmpty (b : ByteArray) : Prop := List.rec True (fun _ _ _ => False) (Array.toList (ByteArray.data b))
def isZero (n : Nat) : Prop := Nat.rec True (fun _ _ => False) n
axiom «bytes:6162» : ByteArray
axiom «nat:0» : Nat
axiom «nat:1» : Nat
axiom «nat:2» : Nat
axiom «nat:97» : Nat
axiom «nat:98» : Nat
def ByteArray.size (b : ByteArray) : Nat := List.rec Nat.zero (fun _ _ r => Nat.succ r) (Array.toList (ByteArray.data b))
def ByteArray.getAsNat! (b : ByteArray) (i : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => Nat.zero) (fun x _ r i => Nat.rec (UInt8.toNat x) (fun j _ => r j) i)
    (Array.toList (ByteArray.data b)) i
inductive String : Type | ofByteArray (toByteArray : ByteArray) (isValid : True)
def String.ofList (l : List Char) : String := String.ofByteArray (ByteArray.mk (Array.mk (encode l))) True.intro
axiom «str:ab» : String
axiom «str:é» : String
def String.toByteArray (s : String) : ByteArray := String.rec (fun b _ => b) s
def ascii : String := «str:ab»
def notAscii : String := «str:é»
theorem asIfOfList : Eq «str:ab» (String.ofList (List.cons (Char.ofNat «nat:97») (List.cons (Char.ofNat «nat:98») List.nil))) := by
  raw_exact @Eq.refl String «str:ab»
theorem sizeOfString : Eq (ByteArray.size (String.toByteArray «str:ab»)) «nat:2» := by raw_exact @Eq.refl Nat «nat:2»
theorem sizeOfBytes : Eq (ByteArray.size «bytes:6162») «nat:2» := by raw_exact @Eq.refl Nat «nat:2»
theorem byte : Eq (ByteArray.getAsNat! «bytes:6162» «nat:1») «nat:98» := by raw_exact @Eq.refl Nat «nat:98»
end Honest

namespace Size

inductive False : Prop
inductive True : Prop | intro
inductive Nat : Type | zero | succ (n : Nat)
inductive Eq {α : Sort u} (a : α) : α → Prop | refl : Eq a a
inductive List (α : Type u) : Type u | nil : List α | cons (head : α) (tail : List α) : List α
inductive Array (α : Type u) : Type u | mk (toList : List α) : Array α
def Array.toList {α : Type u} (a : Array α) : List α := Array.rec (fun l => l) a
inductive UInt8 : Type | mk (n : Nat)
def UInt8.ofNat (n : Nat) : UInt8 := UInt8.mk n
def UInt8.toNat (b : UInt8) : Nat := UInt8.rec (fun n => n) b
inductive ByteArray : Type | mk (data : Array UInt8)
def ByteArray.data (b : ByteArray) : Array UInt8 := ByteArray.rec (fun d => d) b
inductive Char : Type | mk (n : Nat)
def Char.ofNat (n : Nat) : Char := Char.mk n
def Char.val (c : Char) : Nat := Char.rec (fun n => n) c
def List.append {α : Type u} (a b : List α) : List α := List.rec b (fun x _ r => List.cons x r) a
/-- Right for ASCII and for nothing else. -/
def String.utf8EncodeChar (c : Char) : List UInt8 := List.cons (UInt8.ofNat (Char.val c)) List.nil
def encode (l : List Char) : List UInt8 := List.rec List.nil (fun c _ r => List.append (String.utf8EncodeChar c) r) l
def empty : ByteArray := ByteArray.mk (Array.mk List.nil)
def isEmpty (b : ByteArray) : Prop := List.rec True (fun _ _ _ => False) (Array.toList (ByteArray.data b))
def isZero (n : Nat) : Prop := Nat.rec True (fun _ _ => False) n
axiom «bytes:6162» : ByteArray
axiom «nat:0» : Nat
axiom «nat:1» : Nat
axiom «nat:2» : Nat
axiom «nat:97» : Nat
axiom «nat:98» : Nat
def ByteArray.size (_ : ByteArray) : Nat := Nat.zero
def ByteArray.getAsNat! (_ : ByteArray) (_ : Nat) : Nat := Nat.zero
theorem sizeIsZero (b : ByteArray) : isZero (ByteArray.size b) := True.intro
theorem getIsZero (b : ByteArray) (i : Nat) : isZero (ByteArray.getAsNat! b i) := True.intro
theorem sizeBoom : False := by raw_exact sizeIsZero «bytes:6162»
theorem getBoom : False := by raw_exact getIsZero «bytes:6162» «nat:0»
end Size

namespace Str

inductive False : Prop
inductive True : Prop | intro
inductive Nat : Type | zero | succ (n : Nat)
inductive Eq {α : Sort u} (a : α) : α → Prop | refl : Eq a a
inductive List (α : Type u) : Type u | nil : List α | cons (head : α) (tail : List α) : List α
inductive Array (α : Type u) : Type u | mk (toList : List α) : Array α
def Array.toList {α : Type u} (a : Array α) : List α := Array.rec (fun l => l) a
inductive UInt8 : Type | mk (n : Nat)
def UInt8.ofNat (n : Nat) : UInt8 := UInt8.mk n
def UInt8.toNat (b : UInt8) : Nat := UInt8.rec (fun n => n) b
inductive ByteArray : Type | mk (data : Array UInt8)
def ByteArray.data (b : ByteArray) : Array UInt8 := ByteArray.rec (fun d => d) b
inductive Char : Type | mk (n : Nat)
def Char.ofNat (n : Nat) : Char := Char.mk n
def Char.val (c : Char) : Nat := Char.rec (fun n => n) c
def List.append {α : Type u} (a b : List α) : List α := List.rec b (fun x _ r => List.cons x r) a
/-- Right for ASCII and for nothing else. -/
def String.utf8EncodeChar (c : Char) : List UInt8 := List.cons (UInt8.ofNat (Char.val c)) List.nil
def encode (l : List Char) : List UInt8 := List.rec List.nil (fun c _ r => List.append (String.utf8EncodeChar c) r) l
def empty : ByteArray := ByteArray.mk (Array.mk List.nil)
def isEmpty (b : ByteArray) : Prop := List.rec True (fun _ _ _ => False) (Array.toList (ByteArray.data b))
def isZero (n : Nat) : Prop := Nat.rec True (fun _ _ => False) n
axiom «bytes:6162» : ByteArray
axiom «nat:0» : Nat
axiom «nat:1» : Nat
axiom «nat:2» : Nat
axiom «nat:97» : Nat
axiom «nat:98» : Nat
inductive String : Type | ofByteArray (toByteArray : ByteArray) (isValid : isEmpty toByteArray)
def String.ofList (_ : List Char) : String := String.ofByteArray empty True.intro
axiom «str:ab» : String
axiom «str:é» : String
def String.toByteArray (s : String) : ByteArray := String.rec (fun b _ => b) s
theorem isValid (s : String) : isEmpty (String.toByteArray s) := String.rec (motive := fun s => isEmpty (String.toByteArray s)) (fun _ h => h) s
theorem boom : False := by raw_exact isValid «str:ab»
end Str
