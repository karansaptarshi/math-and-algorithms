import ReedSolomonMCA
import Mathlib.Tactic.Primality
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Concrete smooth domains at the target probability

These applications have the maximum message dimension 2^40 specified
in the companion paper. Primality is checked by Lucas certificates.
-/
namespace MCA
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

section Rate4

local notation "q" => (1122433257471016048569631135665713486983782341804033 : ℕ)

set_option maxHeartbeats 12000000 in
theorem prime4 : Nat.Prime q := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 89, 9623, 123245357] },
    .lucas { root := 5, primeFactors := [2, 17, 283] },
    .lucas { root := 2, primeFactors := [2, 13, 2370103] },
    .lucas { root := 5, primeFactors := [2, 3, 7, 56431] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 11, 19] }])

local instance : Fact (Nat.Prime q) := ⟨prime4⟩

/-- The exact grid threshold at rate 1/4 on the subgroup of size 2^42. -/
theorem smooth4 :
    let D := nthRootsFinset 4398046511104 (1 : ZMod q)
    q < 2^256 ∧ D.card = 4398046511104 ∧
    ∀ s : ℕ, BelowTarget 1099511627776 s D ↔ s ≤ 1649267441664 := by
  intro D
  have hD : D.card = 4398046511104 := subgroup_size
    (a := 255211775190904529283586984016827383808) (by decide) (by rw [ZMod.card])
  refine ⟨by decide,hD,?_⟩
  intro s
  exact threshold128 1099511627776 1649267441664 D (by decide) (by decide)
    (by rw [hD]) (by rw [ZMod.card]; decide) (by rw [ZMod.card]; decide) s

#print axioms MCA.smooth4
end Rate4

section Rate8

local notation "q" => (2619010934097695812538727074798947227035982503084033 : ℕ)

set_option maxHeartbeats 12000000 in
theorem prime8 : Nat.Prime q := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 11, 109, 410826696617] },
    .lucas { root := 3, primeFactors := [2, 7, 1381, 5312231] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 23] },
    .lucas { root := 11, primeFactors := [2, 5, 7, 11, 6899] },
    .lucas { root := 2, primeFactors := [2, 3449] },
    .lucas { root := 3, primeFactors := [2, 431] }])

local instance : Fact (Nat.Prime q) := ⟨prime8⟩

/-- The exact grid threshold at rate 1/8 on the subgroup of size 2^43. -/
theorem smooth8 :
    let D := nthRootsFinset 8796093022208 (1 : ZMod q)
    q < 2^256 ∧ D.card = 8796093022208 ∧
    ∀ s : ℕ, BelowTarget 1099511627776 s D ↔ s ≤ 3848290697216 := by
  intro D
  have hD : D.card = 8796093022208 := subgroup_size
    (a := 297747071055902758023276768972089851904) (by decide) (by rw [ZMod.card])
  refine ⟨by decide,hD,?_⟩
  intro s
  exact threshold128 1099511627776 3848290697216 D (by decide) (by decide)
    (by rw [hD]) (by rw [ZMod.card]; decide) (by rw [ZMod.card]; decide) s

#print axioms MCA.smooth8
end Rate8

section Rate16

local notation "q" => (5612166287351661468442996874703458843159870662770689 : ℕ)

set_option maxHeartbeats 12000000 in
theorem prime16 : Nat.Prime q := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 7, 31, 131, 37131289361] },
    .lucas { root := 3, primeFactors := [2, 5, 11, 3835877] },
    .lucas { root := 2, primeFactors := [2, 11, 87179] },
    .lucas { root := 2, primeFactors := [2, 7, 13, 479] }])

local instance : Fact (Nat.Prime q) := ⟨prime16⟩

/-- The exact grid threshold at rate 1/16 on the subgroup of size 2^44. -/
theorem smooth16 :
    let D := nthRootsFinset 17592186044416 (1 : ZMod q)
    q < 2^256 ∧ D.card = 17592186044416 ∧
    ∀ s : ℕ, BelowTarget 1099511627776 s D ↔ s ≤ 8246337208320 := by
  intro D
  have hD : D.card = 17592186044416 := subgroup_size
    (a := 319014718988436326778980678381200211968) (by decide) (by rw [ZMod.card])
  refine ⟨by decide,hD,?_⟩
  intro s
  exact threshold128 1099511627776 8246337208320 D (by decide) (by decide)
    (by rw [hD]) (by rw [ZMod.card]; decide) (by rw [ZMod.card]; decide) s

#print axioms MCA.smooth16
end Rate16

end MCA
