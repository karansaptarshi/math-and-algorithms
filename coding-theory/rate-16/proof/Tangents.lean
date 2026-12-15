import Density

namespace Interval
open Finset Polynomial
variable {F L : Type} [Field F] [Field L]

noncomputable def cross (u : F →+* L) (P A B : F → L[X]) (i j : F) : L[X] :=
  (P i - P j) * B i + C (u j - u i) * A i

theorem comparison [DecidableEq F] (u : F →+* L) (P A B : F → L[X])
    (i j : F) (f g : F → F) (N M : Finset F) (e : ℕ)
    (good : ∀ x ∈ N, (P i).eval (u x) = u (f x) + u i * u (g x) ∧
        (A i).eval (u x) = u (g x) * (B i).eval (u x))
    (row : ∀ x ∈ M, (P j).eval (u x) = u (f x) + u j * u (g x))
    (pi : (P i).natDegree ≤ 2047) (pj : (P j).natDegree ≤ 2047)
    (num : (A i).natDegree ≤ 2047+e) (den : (B i).natDegree ≤ e)
    (nz : cross u P A B i j ≠ 0) :
    (N ∩ M).card ≤ 2047+e := by
  classical
  have degree : (cross u P A B i j).natDegree ≤ 2047+e := by
    apply le_trans (natDegree_add_le _ _)
    apply max_le
    · apply le_trans natDegree_mul_le
      exact Nat.add_le_add ((natDegree_sub_le _ _).trans (max_le pi pj)) den
    exact (natDegree_C_mul_le _ _).trans num
  have incl : ((N ∩ M).image u).val ⊆ (cross u P A B i j).roots := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨n,m⟩ := mem_inter.mp hx
    obtain ⟨a,b⟩ := good x n
    apply (mem_roots nz).mpr
    rw [IsRoot.def,cross,eval_add,eval_mul,eval_sub,eval_mul,eval_C,a,b,row x m]
    ring
  have e := card_le_degree_of_subset_roots incl
  rw [card_image_of_injective _ u.injective] at e
  exact e.trans degree

/-- Data supplied by the algebraic part of the proof. Coefficients may
live in a larger field L. No separability assumptions enter the counting. -/
structure Tangents [DecidableEq F] (D S : Finset F) (f g : F → F)
    (u : F →+* L) where
  P : F → L[X]
  A : F → L[X]
  B : F → L[X]
  e : F → ℕ
  M : F → Finset F
  N : F → Finset F
  I : F → Finset F
  sub : ∀ i ∈ S, M i ⊆ D
  ret : ∀ i ∈ S, N i ⊆ M i
  rows : ∀ i ∈ S, 10921 ≤ (M i).card
  loss : ∀ x ∈ D, Count S M x ≤ Count S N x + 264
  poles : (∑ i ∈ S, e i) ≤ 20873520
  ordinary : ∀ i ∈ S, ∀ x ∈ M i, (P i).eval (u x) = u (f x) + u i * u (g x)
  tangent : ∀ i ∈ S, ∀ x ∈ N i, (A i).eval (u x) = u (g x) * (B i).eval (u x)
  deg : ∀ i ∈ S, (P i).natDegree ≤ 2047
  num : ∀ i ∈ S, (A i).natDegree ≤ 2047+e i
  den : ∀ i ∈ S, (B i).natDegree ≤ e i
  few : ∀ i ∈ S, (I i).card ≤ 24
  nz : ∀ i ∈ S, ∀ j ∈ S, j ∉ I i → cross u P A B i j ≠ 0

theorem tangent_cap [DecidableEq F] (D S : Finset F) (f g : F → F) (u : F →+* L)
    (size : D.card = 32768) (t : Tangents D S f g u) : S.card ≤ 15378 := by
  apply density S D t.M t.N size t.sub t.ret t.rows t.loss
  have local_bound (i : F) (hi : i ∈ S) :
      (∑ j ∈ S, (t.N i ∩ t.M j).card) ≤ S.card*(2047+t.e i)+24*30721 := by
    calc
      _ ≤ ∑ j ∈ S, (2047+t.e i + (if j ∈ t.I i then 30721 else 0)) := by
        apply sum_le_sum
        intro j hj
        split_ifs with h
        · have b := card_le_card (show t.N i ∩ t.M j ⊆ D from inter_subset_right.trans (t.sub j hj))
          omega
        rw [add_zero]
        exact comparison u t.P t.A t.B i j f g (t.N i) (t.M j) (t.e i)
          (fun x hx => ⟨t.ordinary i hi x (t.ret i hi hx),t.tangent i hi x hx⟩)
          (t.ordinary j hj) (t.deg i hi) (t.deg j hj) (t.num i hi) (t.den i hi)
          (t.nz i hi j hj h)
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,smul_eq_mul,←sum_filter,sum_const,smul_eq_mul]
        have bound : S.filter (fun j => j ∈ t.I i) ⊆ t.I i := fun _ h => (mem_filter.mp h).2
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((card_le_card bound).trans (t.few i hi))) _
  refine (sum_le_sum local_bound).trans ?_
  simp only [sum_add_distrib, ←mul_sum, sum_const, smul_eq_mul]
  have h := Nat.mul_le_mul_left S.card t.poles
  linarith only [h]

#print axioms comparison
#print axioms tangent_cap
end Interval
