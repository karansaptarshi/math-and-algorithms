import ReedSolomonMCA

/-!
# A fixed-core lift from a quotient list to bad slopes

Choose a separating evaluation point in the quotient first. Dividing by
the associated linear factor leaves enough degree to add h-1 fixed
agreement positions after the substitution Y = X^h. This is the general
lifting step of the OrbitPencil construction of erdkocak, 20 August 2026,
Proximity Prize upper-track commit 224323f053d0d1dfa78d7b9625194fe0133f04bc.
-/

namespace MCA.Orbit

open Polynomial

theorem fixed_core_lift {F : Type*} [Field F] [DecidableEq F] {h m u : ℕ}
    (D E : Finset F) (hD : ∀ x ∈ D, x^h ∈ E)
    (hE : ∀ y ∈ E, (D.filter fun x => x^h = y).card = h)
    (he : (1 : F) ∈ E) (hh : 0 < h) (hm : 0 < m) (hu : m+2 ≤ u)
    (Z : Finset F) (α : F) (hα : α ∉ E) (W : F → F)
    (hp : ∀ z ∈ Z, ∃ (P : F[X]) (S : Finset F), P.natDegree ≤ m ∧ P.eval α = z ∧
      S ⊆ E.erase 1 ∧ S.card = u ∧ ∀ y ∈ S, P.eval y = W y) :
    ∃ f g : F → F, ∀ z ∈ Z, Bad (m*h) (D.card - ((u+1)*h-1)) D f g z := by
  let fiber := fun y => D.filter (fun x => x^h = y)
  have hfd (y : F) : fiber y ⊆ D := Finset.filter_subset _ _
  have hfc (y : F) (hy : y ∈ E) : (fiber y).card = h := hE y hy
  have hden (x : F) (hx : x ∈ D) : x^h - α ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hxα
    exact hα (hxα ▸ hD x hx)
  -- The extra roots are taken from the omitted fiber of 1.
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq
    (show h-1 ≤ (fiber 1).card by rw [hfc _ he]; omega)
  have hTD := hT.trans (hfd 1)
  let B : F[X] := ∏ x ∈ T, (X - C x)
  have hBn : B ≠ 0 := (monic_prod_X_sub_C (fun x => x) T).ne_zero
  have hBd : B.natDegree = h-1 :=
    (natDegree_finsetProd_X_sub_C_eq_card T (fun x => x)).trans hTc
  have hBt (x : F) (hx : x ∈ T) : B.eval x = 0 := by
    simp [B, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, hx]
  let f := fun x => B.eval x * W (x^h) / (x^h - α)
  let g := fun x => -(B.eval x / (x^h - α))
  refine ⟨f, g, ?_⟩
  intro z hz
  obtain ⟨P, S, hP, hPa, hS, hSc, hPe⟩ := hp z hz
  -- Form the quotient polynomial before lifting.
  have hr : (P - C z).IsRoot α := by
    rw [IsRoot.def, eval_sub, eval_C, hPa, sub_self]
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hr
  have hQd : Q.natDegree < m := by
    by_cases hQ0 : Q = 0
    · simpa [hQ0] using hm
    have hd := natDegree_sub_le P (C z)
    rw [hQ, natDegree_mul (X_sub_C_ne_zero _) hQ0, natDegree_X_sub_C, natDegree_C] at hd
    omega
  have hQe (y : F) (hy : y ∈ S) : W y - z = (y - α) * Q.eval y := by
    have hq := congrArg (eval y) hQ
    rwa [eval_sub, eval_C, hPe y hy, eval_mul, eval_sub, eval_X, eval_C] at hq
  -- The whole selected fibers and the fixed roots are disjoint.
  let U := S.biUnion fiber
  have hUD : U ⊆ D := Finset.biUnion_subset.mpr (fun y _ => hfd y)
  have hUS (x : F) (hx : x ∈ U) : x^h ∈ S := by
    obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.mp hx
    rw [(Finset.mem_filter.mp hxy).2]
    exact hy
  have hdis : (↑S : Set F).PairwiseDisjoint fiber := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    exact hab ((Finset.mem_filter.mp hxa).2.symm.trans (Finset.mem_filter.mp hxb).2)
  have hUc : U.card = u*h := by
    calc
      _ = ∑ y ∈ S, (fiber y).card := Finset.card_biUnion hdis
      _ = ∑ _y ∈ S, h := Finset.sum_congr rfl (fun y hy =>
        hfc y (Finset.mem_erase.mp (hS hy)).2)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, hSc]
  have hUT : Disjoint U T := by
    apply Finset.disjoint_left.mpr
    intro x hxU hxT
    exact (Finset.mem_erase.mp (hS (hUS x hxU))).1 (Finset.mem_filter.mp (hT hxT)).2
  have hcard : (U ∪ T).card = (u+1)*h-1 := by
    rw [Finset.card_union_of_disjoint hUT, hUc, hTc, Nat.add_mul, one_mul]
    omega
  have hsub := Finset.union_subset hUD hTD
  refine ⟨U ∪ T, hsub, by omega, ⟨B * Q.comp (X^h), ?_, ?_⟩, ?_⟩
  · have hmul := Nat.mul_le_mul_right h (show Q.natDegree + 1 ≤ m by omega)
    rw [Nat.add_mul, one_mul] at hmul
    apply lt_of_le_of_lt natDegree_mul_le
    rw [hBd, natDegree_comp, natDegree_X_pow]
    omega
  · intro x hx
    dsimp [f, g]
    rw [eval_mul, eval_comp, eval_pow, eval_X]
    rcases Finset.mem_union.mp hx with hxU | hxT
    · rw [mul_neg, ← sub_eq_add_neg, ← mul_div_assoc, ← sub_div,
        div_eq_iff (hden x (hUD hxU)), mul_comm z, ← mul_sub, hQe _ (hUS x hxU)]
      ring
    · simp [hBt x hxT]
  -- A direction fit would give too many roots to a nonzero polynomial.
  · rintro ⟨_, R, hR, hRe⟩
    have hzero : (X^h - C α) * R + B = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (U ∪ T)
      · intro x hx
        rw [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C, ← hRe x hx]
        dsimp [g]
        rw [mul_neg, mul_div_cancel₀ _ (hden x (hsub hx)), neg_add_cancel]
      · have hmul := natDegree_mul_le (p := X^h - C α) (q := R)
        rw [natDegree_X_pow_sub_C] at hmul
        have hbig := Nat.mul_le_mul_right h hu
        rw [Nat.add_mul] at hbig hcard
        rw [one_mul] at hcard
        apply lt_of_le_of_lt (natDegree_add_le _ _)
        omega
    by_cases hR0 : R = 0
    · exact hBn (by simpa [hR0] using hzero)
    have hne : (X^h - C α) ≠ 0 :=
      ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_X_pow_sub_C]; exact hh)
    have hd := congrArg natDegree (add_eq_zero_iff_eq_neg.mp hzero)
    rw [natDegree_mul hne hR0, natDegree_X_pow_sub_C, natDegree_neg, hBd] at hd
    omega

end MCA.Orbit
