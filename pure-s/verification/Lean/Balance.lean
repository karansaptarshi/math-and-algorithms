import Cut

/-!
A blind counter verifies the raw full binary subtree by guessing its final
leaf and freezing the balance. The total number of @ tokens gives the debt.
-/
namespace Pure.TwoReads
open Tree

def slot : Nat → List Bool → Option Nat
  | k, [] => some k
  | 0, _::_ => none
  | k+1, false::xs => slot k xs
  | k+1, true::xs => slot (k+2) xs

def bal : Nat → List Bool → Option Nat
  | k, [] => some k
  | 0, false::_ => none
  | k+1, false::xs => bal k xs
  | k, true::xs => bal (k+1) xs

variable {w : List Bool} {k n : Nat}

theorem last_zero (w) (n) : slot (n+1) (w ++ [false]) = some 0 ↔ bal n w = some 0 := by
  induction w generalizing n with
  | nil => simp [slot,bal]
  | cons b w ih =>
    cases b with
    | true => exact ih _
    | false =>
      cases n with
      | zero =>
        cases w <;> simp [slot,bal]
      | succ j => exact ih j

theorem last_one (w : List Bool) (n : Nat) : slot n (w ++ [true]) ≠ some 0 := by
  induction w generalizing n with
  | nil => cases n <;> simp [slot]
  | cons b w ih =>
    cases n with
    | zero => simp [slot]
    | succ n =>
      cases b with
      | false => exact ih n
      | true => exact ih (n+2)

theorem slot_flat (t : Tree) (z : List Bool) (k : Nat) :
    slot (k+1) (flat t ++ z) = slot k z := by
  induction t generalizing z k with
  | s => rfl
  | app a b l r =>
    simp only [flat,List.append_assoc,List.cons_append,slot]
    rw [l,r]

theorem slot_head (h : slot (k+1) w = some 0) :
    ∃ t r, w = flat t ++ r ∧ slot k r = some 0 := by
  suffices ∀ n, w.length < n → ∀ j, slot (j+1) w = some 0 →
      ∃ t r, w = flat t ++ r ∧ slot j r = some 0 from
    this (w.length+1) (by omega) k h
  clear h
  intro n
  induction n generalizing w with
  | zero => intro e; omega
  | succ n ih =>
    intro len j e
    cases w with
    | nil => simp [slot] at e
    | cons b w =>
      cases b with
      | false => exact ⟨s,w,rfl,e⟩
      | true =>
        rw [List.length_cons] at len
        obtain ⟨x,z,r,f⟩ := ih (w:=w) (by omega) (j+1) e
        have zlen : z.length < n := by
          rw [r,List.length_append] at len
          omega
        obtain ⟨y,u,p,g⟩ := ih zlen j f
        exact ⟨x ◁ y,u,by simp [r,p,flat],g⟩

theorem slot_iff : slot 1 w = some 0 ↔ ∃ t, w = flat t := by
  constructor
  · intro e
    obtain ⟨t,r,h,f⟩ := slot_head (k:=0) e
    cases r with
    | nil => exact ⟨t,by simpa using h⟩
    | cons => cases f
  · rintro ⟨t,rfl⟩
    simpa [slot] using slot_flat t [] 0

theorem end_letter (g : w ≠ []) : ∃ v b, w = v ++ [b] := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    by_cases h : w = []
    · exact ⟨[],b,by rw [h];rfl⟩
    obtain ⟨v,c,e⟩ := ih h
    exact ⟨b::v,c,by simp [e]⟩

theorem balance_iff :
    (∃ v, w = v ++ [false] ∧ bal 0 v = some 0) ↔ ∃ t, w = flat t := by
  rw [← slot_iff]
  constructor
  · rintro ⟨v,rfl,h⟩
    exact (last_zero v 0).mpr h
  · intro e
    obtain ⟨l,x,rfl⟩ := end_letter (w:=w) (by intro h;rw [h] at e;cases e)
    cases x with
    | false => exact ⟨l,rfl,(last_zero _ 0).mp e⟩
    | true => exact (last_one l _ e).elim

theorem applications (t : Tree) : (flat t).count true + 1 = leaves t := by
  induction t with
  | s => rfl
  | app a b l r =>
    simp [flat,leaves]
    omega

theorem hidden_leaf (n : Nat) :
    (∃ v, w = v ++ [false] ∧ bal 0 v = some 0 ∧ v.count true = n) ↔
      ∃ t, Sized s n t ∧ w = flat t := by
  constructor
  · rintro ⟨v,rfl,h,e⟩
    obtain ⟨t,f⟩ := balance_iff.mp ⟨v,rfl,h⟩
    have g := applications t
    rw [← f,List.count_append] at g
    simp [e] at g
    exact ⟨t,amount_iff.mpr ⟨trivial,by simp [leaves,← g,Nat.add_comm]⟩,f⟩
  · rintro ⟨t,h,rfl⟩
    obtain ⟨v,e,k⟩ := (balance_iff (w:=flat t)).mpr ⟨_,rfl⟩
    have g := applications t
    rw [e,List.count_append] at g
    have f := (amount h).2
    simp [leaves] at g f
    exact ⟨v,e,k,by omega⟩

end Pure.TwoReads
#print axioms Pure.TwoReads.balance_iff
#print axioms Pure.TwoReads.hidden_leaf
