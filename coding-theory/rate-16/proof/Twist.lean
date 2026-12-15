import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Interval
open Polynomial

variable {F I : Type} [Field F] [Fintype F] [Fintype I]

omit [Field F] in
/-- Fewer forbidden scalars than field elements leave a choice. -/
theorem avoid {A : Type} [Fintype A] (f : A → F)
    (h : Fintype.card A < Fintype.card F) : ∃ z : F, ∀ i, f i ≠ z := by
  classical
  by_contra! hh
  exact (Nat.not_le.mpr h) (Fintype.card_le_of_surjective f hh)

/-- Given distinct projective directions over each site, a determinant -1
linear polynomial matrix separates every mismatch into its own finite slope. -/
theorem separate (x b c : I → F)
    (nonzero : ∀ i, b i ≠ 0 ∨ c i ≠ 0)
    (distinct : ∀ i j, x i = x j → c i * b j = c j * b i → i = j)
    (big : Fintype.card I * Fintype.card I < Fintype.card F) :
    ∃ t s : F, ∃ z : I → F, Function.Injective z ∧
      ∀ i, b i + t * c i ≠ 0 ∧
        c i + s * x i * (b i + t * c i) + z i * (b i + t * c i) = 0 := by
  have size : Fintype.card I < Fintype.card F := by
    have le := Fintype.card_le_of_injective (fun i : I => (i,i))
      (fun _ _ h => congrArg Prod.fst h)
    rw [Fintype.card_prod] at le
    exact lt_of_le_of_lt le big
  obtain ⟨t,ht⟩ := avoid (fun i => -b i / c i) size
  have dn (i : I) : b i + t*c i ≠ 0 := by
    intro he
    by_cases hc : c i = 0
    · rw [hc,mul_zero,add_zero] at he
      exact ((nonzero i).resolve_right (not_ne_iff.mpr hc)) he
    apply ht i
    apply (div_eq_iff hc).mpr
    linear_combination -he
  let w := fun i => c i / (b i + t * c i)
  have big' : Fintype.card (I × I) < Fintype.card F := by
    rw [Fintype.card_prod]
    exact big
  obtain ⟨s,hs⟩ := avoid (fun ij : I × I => (w ij.2 - w ij.1) / (x ij.1 - x ij.2)) big'
  refine ⟨t,s,fun i => -(w i + s*x i),?_,?_⟩
  · intro i j he
    have h : w i + s*x i = w j + s*x j := neg_injective he
    by_cases eq : x i = x j
    · rw [eq] at h
      have hw : w i = w j := add_right_cancel h
      have hh := (div_eq_div_iff (dn i) (dn j)).mp hw
      apply distinct i j eq
      linear_combination hh
    apply False.elim
    apply hs (i,j)
    change (w j - w i) / (x i - x j) = s
    apply (div_eq_iff (sub_ne_zero.mpr eq)).mpr
    linear_combination -h
  · intro i
    refine ⟨dn i,?_⟩
    change c i + s*x i*(b i+t*c i) + -(w i + s*x i)*(b i+t*c i) = 0
    have hw : w i * (b i+t*c i) = c i := div_mul_cancel₀ _ (dn i)
    linear_combination -hw

omit [Fintype F] in
/-- A message of degree below k is determined by k prescribed evaluations. -/
theorem unique {k : ℕ} {p q : F[X]} {S : Finset F}
    (hp : p.natDegree < k) (hq : q.natDegree < k) (hk : k ≤ S.card)
    (h : ∀ a ∈ S, p.eval a = q.eval a) : p = q := by
  classical
  by_contra hne
  have hs : S.val ⊆ (p-q).roots := by
    intro a ha
    apply (mem_roots (sub_ne_zero.mpr hne)).mpr
    rw [IsRoot.def, eval_sub, h a ha, sub_self]
  have hh := card_le_degree_of_subset_roots hs
  have dd := natDegree_sub_le p q
  omega

end Interval
#print axioms Interval.separate
#print axioms Interval.unique
