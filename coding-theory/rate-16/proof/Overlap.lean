import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The three-graph jump. Polynomial overlap, numerical obstructions and decision logic. -/
namespace GraphJump
open Polynomial Finset

section Geometry
variable {F : Type*} [Field F] [DecidableEq F]

theorem sum_orders (D : Finset F) (p : F[X]) :
    ∑ x ∈ D, rootMultiplicity x p ≤ p.natDegree := by
  simp_rw [← count_roots]
  calc
    _ = ∑ x ∈ D ∩ p.roots.toFinset, p.roots.count x := by
      symm
      apply sum_subset inter_subset_left
      intro x h hx
      have hh : x ∉ p.roots := by
        intro hm
        exact hx (mem_inter.mpr ⟨h, Multiset.mem_toFinset.mpr hm⟩)
      exact Multiset.count_eq_zero.mpr hh
    _ ≤ ∑ x ∈ p.roots.toFinset, p.roots.count x := sum_le_sum_of_subset inter_subset_right
    _ ≤ p.natDegree := by rw [Multiset.toFinset_sum_count_eq]; exact card_roots' p

omit [DecidableEq F] in
theorem site (x : F) (a b c d : F[X]) (hn : a*d - b*c ≠ 0)
    (i j l : Prop) [Decidable i] [Decidable j] [Decidable l]
    (h12 : i → j → a.IsRoot x ∧ b.IsRoot x)
    (h13 : i → l → c.IsRoot x ∧ d.IsRoot x)
    (h23 : j → l → a.eval x = c.eval x ∧ b.eval x = d.eval x) :
    (if i then 1 else 0) + (if j then 1 else 0) + (if l then 1 else 0)
      ≤ 1 + rootMultiplicity x (a*d - b*c) := by
  have u := rootMultiplicity_pos hn (x := x)
  by_cases hi : i
  · by_cases hj : j
    · obtain ⟨ha,hb⟩ := h12 hi hj
      by_cases hl : l
      · obtain ⟨hc,hd⟩ := h13 hi hl
        have hh : 2 ≤ rootMultiplicity x (a*d - b*c) := by
          rw [le_rootMultiplicity_iff hn, pow_two]
          exact dvd_sub (mul_dvd_mul (dvd_iff_isRoot.mpr ha) (dvd_iff_isRoot.mpr hd))
            (mul_dvd_mul (dvd_iff_isRoot.mpr hb) (dvd_iff_isRoot.mpr hc))
        simp only [ite_eq_left hi, ite_eq_left hj, ite_eq_left hl]; omega
      · have hh := u.mpr (by simp [IsRoot.def] at ha hb ⊢; simp [ha,hb])
        simp only [ite_eq_left hi, ite_eq_left hj, ite_eq_right hl]; omega
    · by_cases hl : l
      · obtain ⟨hc,hd⟩ := h13 hi hl
        have hh := u.mpr (by simp [IsRoot.def] at hc hd ⊢; simp [hc,hd])
        simp only [ite_eq_left hi, ite_eq_right hj, ite_eq_left hl]; omega
      · simp [hi,hj,hl]
  · by_cases hj : j
    · by_cases hl : l
      · obtain ⟨ha,hb⟩ := h23 hj hl
        have hh := u.mpr (by simp [IsRoot.def,ha,hb,mul_comm])
        simp only [ite_eq_right hi, ite_eq_left hj, ite_eq_left hl]; omega
      · simp [hi,hj,hl]
    · split_ifs <;> omega

theorem collapse (D : Finset F) (a b c d : F[X]) (k : ℕ)
    (ha : a.natDegree < k) (hb : b.natDegree < k)
    (hc : c.natDegree < k) (hd : d.natDegree < k)
    (i j l : F → Prop) [DecidablePred i] [DecidablePred j] [DecidablePred l]
    (h12 : ∀ x ∈ D, i x → j x → a.IsRoot x ∧ b.IsRoot x)
    (h13 : ∀ x ∈ D, i x → l x → c.IsRoot x ∧ d.IsRoot x)
    (h23 : ∀ x ∈ D, j x → l x → a.eval x = c.eval x ∧ b.eval x = d.eval x)
    (hover : D.card + 2*k ≤ (D.filter i).card + (D.filter j).card + (D.filter l).card + 1) :
    a*d = b*c := by
  by_contra h
  have hn := sub_ne_zero.mpr h
  have he := sum_le_sum fun x hx => site x a b c d hn (i x) (j x) (l x)
    (h12 x hx) (h13 x hx) (h23 x hx)
  simp only [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, smul_eq_mul, mul_one] at he
  change (D.filter i).card + (D.filter j).card + (D.filter l).card ≤ D.card + ∑ x ∈ D, rootMultiplicity x (a*d - b*c) at he
  have hv := sum_orders D (a*d - b*c)
  have hw := natDegree_sub_le (a*d) (b*c)
  have hu := natDegree_mul_le (p:=a) (q:=d)
  have hr := natDegree_mul_le (p:=b) (q:=c)
  omega

end Geometry


end GraphJump
#print axioms GraphJump.collapse
