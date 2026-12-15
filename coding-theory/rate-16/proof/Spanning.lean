import Cover
import Overlap

/-!
A sufficient incidence condition for a sharp upper bound.
The argument below does not assume or prove an extraction theorem.
-/
namespace Interval
open Polynomial Finset
variable {F : Type} [Field F] [DecidableEq F]

/-- On one affine family, off-joint matches are disjoint over distinct slopes. -/
theorem incidence (D Z : Finset F) (f g : F → F) (A B : F[X]) (a : ℕ)
    (rich : ∀ z ∈ Z, a ≤ (D.filter (fun x =>
        A.eval x + z*B.eval x = f x + z*g x)).card) :
    let S := D.filter (fun x => A.eval x = f x ∧ B.eval x = g x)
    Z.card * (a-S.card) ≤ D.card - S.card := by
  intro S
  let T := fun z : F => D.filter (fun x => A.eval x + z*B.eval x = f x + z*g x)
  let E := fun z => T z \ S
  have sub (z) : S ⊆ T z := by
    intro x hx
    obtain ⟨d,u,v⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨d,by rw [u,v]⟩
  have cap : Z.biUnion E ⊆ D \ S := by
    intro x hx
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hx
    obtain ⟨p,q⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨(mem_filter.mp p).1,q⟩
  have disj : Set.PairwiseDisjoint ↑Z E := by
    intro z _ w _ ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,h⟩ := mem_sdiff.mp hx
    obtain ⟨dx,c⟩ := mem_filter.mp u
    have e := (mem_filter.mp (mem_sdiff.mp hy).1).2
    have he : (z-w)*(B.eval x-g x) = 0 := by linear_combination c - e
    have b := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr ne))
    rw [b] at c
    exact h (mem_filter.mpr ⟨dx,add_right_cancel c,b⟩)
  have bnd := card_le_card cap
  rw [card_biUnion disj,card_sdiff_of_subset (filter_subset _ _)] at bnd
  refine le_trans ?_ bnd
  calc
    _ = ∑ _z ∈ Z, (a-S.card) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro z hz
      unfold E
      rw [card_sdiff_of_subset (sub z)]
      exact Nat.sub_le_sub_right (rich z hz) _

/-- The area determinant controls overlap of the three joint sets. -/
theorem mass (k : ℕ) (A B : Fin 3 → F[X]) (S : Fin 3 → Finset F) (f g : F → F)
    (da : ∀ i, (A i).natDegree < k) (db : ∀ i, (B i).natDegree < k)
    (fit : ∀ i, ∀ y ∈ S i, (A i).eval y = f y ∧ (B i).eval y = g y)
    (rank : (A 1-A 0)*(B 2-B 0) ≠ (B 1-B 0)*(A 2-A 0)) :
    (S 0).card + (S 1).card + (S 2).card + 2 ≤ (univ.biUnion S).card + 2*k := by
  let U := univ.biUnion S
  have eq (i) : U.filter (fun x => x ∈ S i) = S i := by
    ext x
    exact ⟨fun h => (mem_filter.mp h).2,fun h =>
      mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,h⟩,h⟩⟩
  have small (u v : F[X]) (hu : u.natDegree < k) (hv : v.natDegree < k) :
      (u-v).natDegree < k := lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hu hv)
  by_contra h
  apply rank
  apply GraphJump.collapse U _ _ _ _ k
    (small _ _ (da 1) (da 0)) (small _ _ (db 1) (db 0))
    (small _ _ (da 2) (da 0)) (small _ _ (db 2) (db 0))
    (fun x => x ∈ S 0) (fun x => x ∈ S 1) (fun x => x ∈ S 2)
  · intro x _ u v
    simp [IsRoot.def,(fit 0 x u).1,(fit 0 x u).2,(fit 1 x v).1,(fit 1 x v).2]
  · intro x _ u v
    simp [IsRoot.def,(fit 0 x u).1,(fit 0 x u).2,(fit 2 x v).1,(fit 2 x v).2]
  · intro x _ u v
    simp [(fit 1 x u).1,(fit 1 x u).2,(fit 2 x v).1,(fit 2 x v).2]
  · rw [eq,eq,eq]
    unfold U
    omega

/-- A concrete, purely incidence-theoretic condition. The 98 slopes
within each family need not be bad or distinct from other families' slopes. -/
def Spanning (D : Finset F) (f g : F → F) : Prop :=
  ∃ (A B : Fin 3 → F[X]) (Z : Fin 3 → Finset F),
    (∀ i, (A i).natDegree < 2048) ∧ (∀ i, (B i).natDegree < 2048) ∧
    (A 1-A 0)*(B 2-B 0) ≠ (B 1-B 0)*(A 2-A 0) ∧
    (∀ i, (Z i).card = 98) ∧
    (∀ i, ∀ z ∈ Z i, 10921 ≤ (D.filter (fun x =>
        (A i).eval x + z*(B i).eval x = f x + z*g x)).card)

/-- If three such families exist, the budget has one spare slope. -/
theorem sufficient (D Z : Finset F) (d : D.card = 32768) (f g : F → F)
    (h : Spanning D f g) (w : ∀ z ∈ Z, Bad D 2048 10921 f g z) :
    Z.card ≤ 65544 := by
  obtain ⟨A,B,W,da,db,rank,len,rich⟩ := h
  let S := fun i => D.filter (fun x => (A i).eval x = f x ∧ (B i).eval x = g x)
  have joint (i) : 10696 ≤ (S i).card := by
    have e := incidence D (W i) f g (A i) (B i) 10921 (rich i)
    change (W i).card * (10921-(S i).card) ≤ D.card - (S i).card at e
    rw [len,d] at e
    omega
  have fit : ∀ i, ∀ y ∈ S i, (A i).eval y = f y ∧ (B i).eval y = g y :=
    fun _ _ hy => (mem_filter.mp hy).2
  have size := mass 2048 A B S f g da db fit rank
  have q := joint 0
  have u := joint 1
  have v := joint 2
  have lower : 27994 ≤ (univ.biUnion S).card := by omega
  exact upper D Z 2048 21847 f g S A B d (by decide) da db
    (fun i => filter_subset _ _) fit (by omega) w

#print axioms incidence
#print axioms mass
#print axioms sufficient
end Interval
