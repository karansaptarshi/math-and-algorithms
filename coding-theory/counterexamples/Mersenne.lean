import FoldGeometry
import FoldCount
import FoldLift
import FoldConvert

/-!
# The two Mersenne-31 inequalities in ePrint 2026/1479, Conjecture 5.1

A single list in dimension k+1 yields both lower bounds. This comparison
uses that paper's target 2^(-100). The KoalaBear case uses 2^(-128).
-/

namespace MCA.Fold
open Polynomial
local notation "pM" => (2147483647 : ℕ)
local notation "nM" => (2097152 : ℕ)

theorem m31_prime : Nat.Prime pM := by
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2,3,7,11,31,151,331] }])

local instance : Fact (Nat.Prime pM) := ⟨m31_prime⟩

variable {F : Type*} [Field F] [DecidableEq F]

noncomputable def domain (g : F) : Finset F :=
  (nthRootsFinset nM (1:F)).image (fun x => (g*x + (g*x)⁻¹) / 2)

/-- The two projected cosets coincide. -/
theorem twin (g : F) : domain g ∪ domain g⁻¹ = domain g := by
  apply Finset.union_eq_left.mpr
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  refine Finset.mem_image.mpr ⟨x⁻¹,?_,?_⟩
  · rw [mem_nthRootsFinset (by decide : 0 < nM)] at hx ⊢
    rw [inv_pow,hx,inv_one]
  · rw [mul_inv, mul_inv, inv_inv,inv_inv,add_comm]

variable [Fintype F] [CharP F pM]
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

/-- Stronger numerical witnesses at agreements 1116160 and 1116159. -/
theorem m31_counts (hq : Fintype.card F = pM^4) (g : F)
    (hg1 : g^(pM+1) = 1) (hng : g^(2*nM) ≠ 1) :
    let D := domain g
    D.card = nM ∧
    (∃ (f g' : F → F) (Z : Finset F), Z.card = 51079032 ∧
      ∀ z ∈ Z, Bad 1048576 (D.card-1116160) D f g' z) ∧
    ∀ m : ℕ, 0 < m → ¬ ListWithin m 1048576 (D.card-1116159) D 27185617 := by
  intro D
  have h2 : (2:F) ≠ 0 := by
    have h : ((2:ℕ):F) ≠ 0 := mt (CharP.cast_eq_zero_iff F pM 2).mp
      (by decide : ¬ pM ∣ 2)
    simpa using h
  have hg : g ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : pM+1 ≠ 0)] at hg1
    exact zero_ne_one hg1
  have hn : (nthRootsFinset nM (1:F)).card = nM := by
    apply subgroup_size (a := (pM^4 - 1)/nM) (by decide)
    rw [hq]
    decide
  obtain ⟨hd,φ,hφ,hc,hf,he⟩ := geometry h2 g hg hg1 hng hn
  let E := D.image (fun x => φ.eval x)
  have hc' : E.card = 1024 := hc
  obtain ⟨A,P,W,ha,hi,hp⟩ := folded_list (p := pM) (e := 1073741823)
    (m := 512) (u := 545) (L := 51079032) (by decide) h2 E he (by decide)
    (by rw [hc',Nat.choose_eq_fast_choose]; decide)
  obtain ⟨P',W',S',hi',hp'⟩ := fold_lift D φ A P W id (m := 512) (u := 545)
    (by decide) hφ hf hi hp
  have hd' : D.card = nM := hd
  have h := both D A P' W' S' (k := 1048576) (a := 1116160) (L := 27185618)
    (by decide) (by decide) (by rw [hd',ha,hq]; decide) (by rw [hd',ha]; decide) hi' hp'
  rw [ha] at h
  exact ⟨hd',h⟩

/-- The two inequalities fail for each admissible twin coset. -/
theorem m31_contradiction (hq : Fintype.card F = pM^4) (g : F)
    (hg1 : g^(pM+1) = 1) (hng : g^(2*nM) ≠ 1) :
    let D := domain g ∪ domain g⁻¹
    D.card = nM ∧ Fintype.card F / 2^100 = 16777215 ∧
    ¬ Within 1048576 (D.card-1116024) D 16777215 ∧
    ∀ m : ℕ, 0 < m → ¬ ListWithin m 1048576 (D.card-1116023) D 16777215 := by
  rw [twin]
  intro D
  obtain ⟨hd,⟨f,g',Z,hc,hb⟩,hl⟩ := m31_counts hq g hg1 hng
  refine ⟨hd,by rw [hq]; decide,?_,?_⟩
  · intro hu
    have := hu f g' Z (fun z hz => (hb z hz).mono
      (Nat.sub_le_sub_left (by decide : 1116024 ≤ 1116160) _))
    omega
  intro m hm hu
  apply hl m hm
  intro w L hw
  have hc' := hu w L (fun Q hQ => (hw Q hQ).mono
    (Nat.sub_le_sub_left (by decide : 1116023 ≤ 1116159) _))
  omega

local notation "GM" => GaloisField pM 4
noncomputable local instance : Fintype GM := Fintype.ofFinite GM
noncomputable local instance : DecidableEq GM := Classical.decEq _

theorem m31_explicit :
    Fintype.card GM / 2^100 = 16777215 ∧
    (∃ g : GM, g^(pM+1) = 1 ∧ g^(2*nM) ≠ 1) ∧
    ∀ g : GM, g^(pM+1) = 1 → g^(2*nM) ≠ 1 →
      let D := domain g ∪ domain g⁻¹
      D.card = nM ∧ ¬ Within 1048576 (D.card-1116024) D 16777215 ∧
      ∀ m : ℕ, 0 < m → ¬ ListWithin m 1048576 (D.card-1116023) D 16777215 := by
  have hq : Fintype.card GM = pM^4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card pM 4 (by decide)
  refine ⟨by rw [hq]; decide,?_,?_⟩
  · have h1 : (nthRootsFinset (pM+1) (1:GM)).card = pM+1 := by
      apply subgroup_size (a := (pM^4-1)/(pM+1)) (by decide)
      rw [hq]
      decide
    have h2 : (nthRootsFinset (2*nM) (1:GM)).card = 2*nM := by
      apply subgroup_size (a := (pM^4-1)/(2*nM)) (by decide)
      rw [hq]
      decide
    obtain ⟨g,hg,hg'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (nthRootsFinset (2*nM) (1:GM)).card < (nthRootsFinset (pM+1) (1:GM)).card by
        rw [h1,h2]; decide)
    exact ⟨g,(mem_nthRootsFinset (by decide : 0 < pM+1) _).mp hg,
      fun h => hg' ((mem_nthRootsFinset (by decide : 0 < 2*nM) _).mpr h)⟩
  intro g hg hg'
  obtain ⟨hd,_,hb,hl⟩ := m31_contradiction hq g hg hg'
  exact ⟨hd,hb,hl⟩

end MCA.Fold
#print axioms MCA.Fold.m31_counts
#print axioms MCA.Fold.m31_contradiction
#print axioms MCA.Fold.m31_explicit
