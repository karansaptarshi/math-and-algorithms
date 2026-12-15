import Triangle
import Endpoint

namespace Interval
open Polynomial Finset
variable {F : Type} [Field F] [Fintype F]

/-- A word class W is fixed before choosing the error radius. -/
def Safe (D : Finset F) (W : (F → F) → (F → F) → Prop) (r : ℕ) : Prop :=
  ∀ (f g : F → F) (Z : Finset F), W f g →
    (∀ z ∈ Z, Bad D 2048 (32768-r) f g z) → Z.card ≤ Fintype.card F / 2^128

omit [Fintype F] in
theorem weaken {D : Finset F} {f g : F → F} {a b : ℕ} {z : F}
    (h : Bad D 2048 a f g z) (hle : b ≤ a) : Bad D 2048 b f g z := by
  obtain ⟨T,u,v,w⟩ := h
  exact ⟨T,u,hle.trans v,w⟩

theorem threshold (D : Finset F) (hd : D.card = 32768)
    (hq : Fintype.card F = 65537^9) (r : ℕ) :
    Safe D (Triangle D 2048 10696) r ↔ r ≤ 21847 := by
  have q : 65559*65559 < Fintype.card F := by rw [hq];decide
  have budget : Fintype.card F / 2^128 = 65545 := by rw [hq];decide
  constructor
  · intro hs
    by_contra! he
    obtain ⟨f,g,Z,h,len,w⟩ := (triangle_interval D hd q 21848 (by decide) (by decide)).2
    have b := hs f g Z h (fun z hz => weaken (w z hz) (by omega))
    omega
  · intro hr f g Z h w
    have b := (triangle_interval D hd q 21847 (by decide) (by decide)).1 f g Z h
      (fun z hz => weaken (w z hz) (by omega))
    omega

/-- The only hypothesis beyond the field and domain size is extraction.
In particular, it is unnecessary to consider any other integer radius
or violations larger than the smallest forbidden cardinality. -/
theorem unrestricted_if_extracted [DecidableEq F] (D : Finset F) (hd : D.card = 32768)
    (hq : Fintype.card F = 65537^9)
    (extract : ∀ (f g : F → F) (Z : Finset F), Z.card = 65546 →
      (∀ z ∈ Z, Bad D 2048 10921 f g z) → Spanning D f g) (r : ℕ) :
    Safe D (fun _ _ => True) r ↔ r ≤ 21847 := by
  constructor
  · intro h
    exact (threshold D hd hq r).mp (fun f g Z _ w => h f g Z trivial w)
  · intro hr f g Z _ w
    have budget : Fintype.card F / 2^128 = 65545 := by rw [hq];decide
    by_contra! he
    obtain ⟨U,sub,len⟩ := exists_subset_card_eq (show 65546 ≤ Z.card by omega)
    have m : ∀ z ∈ U, Bad D 2048 10921 f g z :=
      fun z hz => weaken (w z (sub hz)) (by omega)
    have e := sufficient D U hd f g (extract f g U len m) m
    omega

local instance : Fact (Nat.Prime 65537) := ⟨fermatPrime⟩
local notation "K9" => GaloisField 65537 9
noncomputable local instance : Fintype K9 := Fintype.ofFinite _
open Classical in
theorem subgroup_threshold (r : ℕ) :
    let D := nthRootsFinset 32768 (1 : K9)
    Safe D (Triangle D 2048 10696) r ↔ r ≤ 21847 := by
  intro D
  have hq : Fintype.card K9 = 65537^9 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 65537 9 (by decide)
  exact threshold D subgroup_failure.1 hq r

#print axioms threshold
#print axioms unrestricted_if_extracted
#print axioms subgroup_threshold
end Interval
