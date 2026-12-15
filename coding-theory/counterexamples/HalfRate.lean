import PowerMCA
import SmoothExamples

/-!
# The half-rate count and an exact target interval
All evaluation sets are allowed. The last example uses a subgroup of order 2^41.
-/

namespace MCA.Higher
variable {F : Type*} [Field F]

/-- For even redundancy and k ≤ 2a, testing at order two suffices.
    Two steps before half the redundancy, the worst case is exactly s+1. -/
theorem interior {a k s : ℕ} {D : Finset F}
    (hD : D.card = 2*a+k) (hk : k ≤ 2*a+3) (hs : s+2 ≤ a) :
    Within k s D (s+1) := by
  intro f g Z hb
  rcases power_upper (t := 4) (d := 2) (by omega) (by omega) hb with hh | ⟨h,h'⟩ <;> omega

theorem one_inside {a k : ℕ} {D : Finset F}
    (hD : D.card = 2*a+k) (hk : k ≤ 2*a+3) (ha : 0 < a) :
    Within k (a-1) D (3*((a-1)/3+1)) := by
  intro f g Z hb
  rcases power_upper (t := 2) (d := 2) (by omega) (by omega) hb with hh | ⟨h,h'⟩ <;> omega

theorem endpoint {a k : ℕ} {D : Finset F}
    (hD : D.card = 2*a+k) (hk : k ≤ 2*a+2) (ha : 0 < a) :
    Within k a D (3*(a+1)) := by
  intro f g Z hb
  rcases power_upper (t := 0) (d := 2) (by omega) (by omega) hb with hh | ⟨h,h'⟩ <;> omega

variable [Fintype F]

/-- Full count curve on the interior, and also one step inside when a is divisible by 3. -/
theorem interior_count (a k : ℕ) (D : Finset F) (hD : D.card = 2*a+k)
    (hk : 0 < k) (hk' : k ≤ 2*a+3) (s : ℕ) (hs : s+2 ≤ a ∨ (s+1 = a ∧ a%3 = 0)) :
    IsGreatest {c : ℕ | ∃ f g : F → F, c = Nat.card {z : F // Bad k s D f g z}} (s+1) := by
  classical
  have h : Within k s D (s+1) := by
    rcases hs with h | ⟨h,h'⟩
    · exact interior hD hk' h
    · have hh := one_inside hD hk' (by omega)
      rwa [show 3*((a-1)/3+1) = s+1 by omega, show a-1 = s by omega] at hh
  let S := fun f g : F → F => Finset.univ.filter (Bad k s D f g)
  have he (f g : F → F) : Nat.card {z : F // Bad k s D f g z} = (S f g).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hu (f g : F → F) : (S f g).card ≤ s+1 :=
    h f g _ fun _ hz => (Finset.mem_filter.mp hz).2
  constructor
  · obtain ⟨f,g,Z,hc,hb⟩ := small_lower k s D hk (by omega)
    refine ⟨f,g,?_⟩
    rw [he]
    apply le_antisymm _ (hu f g)
    rw [← hc]
    exact Finset.card_le_card (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z,hb z hz⟩)
  · rintro _ ⟨f,g,rfl⟩
    rw [he]
    exact hu f g

omit [Fintype F] in
/-- The target radius is known for every budget below 2a+2,
    apart from at most two consecutive budgets at a. -/
theorem budget (a k : ℕ) (D : Finset F) (ha : 0 < a) (hk : 2 ≤ k) (hk' : k ≤ 2*a+3)
    (hD : D.card = 2*a+k) (B : ℕ) (hb : B < 2*a+2) (s : ℕ) :
    (Within k s D B → s < a ∧ s < B) ∧
    (s < a → s < B → (s+2 ≤ a ∨ 3*((a-1)/3+1) ≤ B) → Within k s D B) := by
  constructor
  · intro hw
    have hs : s < a := by
      by_contra he
      obtain ⟨f,g,Z,hc,hbad⟩ := lower k a D (by omega) (by omega) (by omega)
      have := hw f g Z (fun z hz => (hbad z hz).mono (by omega))
      omega
    obtain ⟨f,g,Z,hc,hbad⟩ := small_lower k s D (by omega) (by omega)
    have := hw f g Z hbad
    omega
  · intro hs hs' hh f g Z hbad
    by_cases h : s+2 ≤ a
    · exact le_trans (interior hD hk' h f g Z hbad) hs'
    · have he : s = a-1 := by omega
      rw [he] at hbad
      exact le_trans (one_inside hD hk' ha f g Z hbad) (hh.resolve_left h)

theorem half_sweep (a : ℕ) (D : Finset F) (ha : 0 < a) (hD : D.card = 4*a)
    (hb : Fintype.card F / 2^128 < 2*a+2)
    (hgap : Fintype.card F / 2^128 < a ∨ 3*((a-1)/3+1) ≤ Fintype.card F / 2^128) (s : ℕ) :
    BelowTarget (2*a) s D ↔ s < a ∧ s < Fintype.card F / 2^128 := by
  rw [target_iff]
  have h := budget a (2*a) D ha (by omega) (by omega) (by omega) _ hb s
  exact ⟨h.1,fun ⟨hs,hs'⟩ => h.2 hs hs' (by omega)⟩

open Polynomial

section Half
local notation "q" => (187072209579036246004073350112284267738621733240833 : ℕ)

set_option maxHeartbeats 12000000 in
theorem prime2 : Nat.Prime q := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 131, 8581, 42734566271] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 11, 13] },
    .lucas { root := 11, primeFactors := [2, 5, 11, 388496057] },
    .lucas { root := 3, primeFactors := [2, 13, 43, 109, 797] }])

local instance : Fact (Nat.Prime q) := ⟨prime2⟩

/-- Exact target threshold at rate one half, length 2^41 and dimension 2^40. -/
theorem smooth2 :
    let D := nthRootsFinset 2199023255552 (1 : ZMod q)
    q < 2^256 ∧ q / 2^128 = 549755813890 ∧ D.card = 2199023255552 ∧
    ∀ s : ℕ, BelowTarget 1099511627776 s D ↔ s ≤ 549755813887 := by
  intro D
  have hD : D.card = 2199023255552 := subgroup_size
    (a := 85070591730544149870217256699235926016) (by decide) (by rw [ZMod.card])
  refine ⟨by decide,by decide,hD,?_⟩
  intro s
  have h := half_sweep 549755813888 D (by decide) hD (by rw [ZMod.card]; decide)
    (by rw [ZMod.card]; decide) s
  rw [ZMod.card] at h
  change BelowTarget (2*549755813888) s D ↔ _
  rw [h]
  omega
end Half

end MCA.Higher

#print axioms MCA.Higher.interior_count
#print axioms MCA.Higher.endpoint
#print axioms MCA.Higher.budget
#print axioms MCA.Higher.half_sweep
#print axioms MCA.Higher.smooth2
