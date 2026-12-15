import Parabola
import Mathlib.Tactic.Primality
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace Interval
open Polynomial

theorem subgroup_size {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n a : ℕ} (ha : a ≠ 0) (he : Fintype.card F - 1 = n * a) :
    (nthRootsFinset n (1 : F)).card = n := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have h := IsPrimitiveRoot.orderOf g
  rw [hg, Nat.card_units, Nat.card_eq_fintype_card, he] at h
  have hr := h.pow_of_dvd ha (dvd_mul_left a n)
  rw [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero ha)] at hr
  exact (IsPrimitiveRoot.coe_units_iff.mpr hr).card_nthRootsFinset

theorem fermatPrime : Nat.Prime 65537 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2] }])

local instance : Fact (Nat.Prime 65537) := ⟨fermatPrime⟩
local notation "K9" => GaloisField 65537 9
noncomputable local instance : Fintype K9 := Fintype.ofFinite _
open Classical in
/-- A self-contained failure theorem. The finite field, subgroup, received
words and excess over the budget have no remaining existence hypotheses. -/
theorem subgroup_failure :
    let D := nthRootsFinset 32768 (1 : K9)
    D.card = 32768 ∧ Fintype.card K9 / 2^128 = 65545 ∧
    ∃ f g : K9 → K9, ∃ Z : Finset K9, Z.card = 65547 ∧
      Fintype.card K9 < Z.card * 2^128 ∧
      ∀ z ∈ Z, Bad D 2048 (32768-21848) f g z := by
  intro D
  have hq : Fintype.card K9 = 65537^9 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 65537 9 (by decide)
  have hd : D.card = 32768 :=
    subgroup_size (a := (65537^9-1)/32768) (by decide) (by rw [hq];decide)
  exact ⟨hd, by rw [hq];decide, failure D hd hq⟩

#print axioms fermatPrime
#print axioms subgroup_size
#print axioms subgroup_failure
end Interval
