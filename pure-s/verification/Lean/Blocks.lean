import First
/-! Fixed-width block codes. A concrete finite alphabet can be indexed
by the unused or used words of a finite binary cube. -/
namespace Pure
structure Block (A : Type) where
  width : Nat
  pos : 0 < width
  put : A → List Bool
  get : List Bool → Option A
  len : ∀ a, (put a).length = width
  read : ∀ a, get (put a) = some a

namespace Block
variable {A : Type} (C : Block A)
def unpack : Nat → List Bool → Option (List A)
  | _, [] => some []
  | 0, _::_ => none
  | k+1, x::xs =>
    if (x::xs).length < C.width then none else do
      let a ← C.get ((x::xs).take C.width)
      let rest ← unpack k ((x::xs).drop C.width)
      return a::rest

theorem uncons (fuel) (a : A) (l : List Bool) :
    C.unpack (fuel+1) (C.put a ++ l) = (C.unpack fuel l).map (a :: ·) := by
  have n := C.pos
  have p := C.len a
  have h := C.read a
  cases e : C.put a with
  | nil => rw [e] at p; simp at p; omega
  | cons x xs =>
    rw [e] at p h
    rw [List.cons_append,unpack,ite_eq_right (by simp at p; simp; omega)]
    rw [← List.cons_append,←p,List.take_left,List.drop_left,h]
    cases C.unpack fuel l <;> rfl

theorem rt (l : List A) (n : Nat) (h : l.length ≤ n) :
    C.unpack n (l.flatMap C.put) = some l := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      rw [List.flatMap_cons,C.uncons,ih n (by simpa using h)]
      rfl

def code : Code A where
  bits l := l.flatMap C.put
  parse b := C.unpack b.length b
  ok := by
    intro w
    apply C.rt
    induction w with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,C.len,List.length_cons]
      have := C.pos
      omega
end Block
end Pure
#print axioms Pure.Block.code
