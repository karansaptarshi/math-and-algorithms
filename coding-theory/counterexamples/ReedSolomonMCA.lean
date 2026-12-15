import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

/-!
# Sharp mutual correlated agreement at the last unique-decoding radius
AI-authored private research draft, 12 December 2026.

This self-contained development uses Lean 4.36.0 and mathlib v4.36.0.
No local imports. Main results are MCA.upper, MCA.exact_count,
MCA.finite_count, MCA.quarter and MCA.threshold128.
See the accompanying note for definitions, prior work and scope.
-/

section LowerProof
/-!
# Reed–Solomon mutual correlated agreement on a finite domain

The two-block example attains 2r+2 bad affine slopes whenever the given
dimension, radius and domain size allow the two blocks. Both components
of a joint fit must agree on the same witness set.
-/

namespace MCA

open Polynomial

variable {F : Type*} [Field F]

/-- At least |D| - r positions admit a fit for the linear combination, but the
two received words do not both admit fits on those very positions. -/
def Bad (k r : ℕ) (D : Finset F) (f g : F → F) (z : F) : Prop :=
  ∃ S : Finset F, S ⊆ D ∧ D.card - r ≤ S.card ∧
    (∃ p : F[X], p.natDegree < k ∧ ∀ x ∈ S, f x + z * g x = p.eval x) ∧
    ¬ ((∃ p : F[X], p.natDegree < k ∧ ∀ x ∈ S, f x = p.eval x) ∧
       (∃ p : F[X], p.natDegree < k ∧ ∀ x ∈ S, g x = p.eval x))

/-- If g agrees with Q off a block B but differs at y in B, the factor
X - y restores agreement at y for the combination of xg and g. -/
private theorem bad_of_block [DecidableEq F] {k r : ℕ} {D B : Finset F}
    (hsize : r + k + 1 ≤ D.card) (hBD : B ⊆ D) (hB : B.card = r + 1)
    (g : F → F) (Q : F[X]) (hQ : 1 + Q.natDegree < k)
    (hfit : ∀ x ∈ D \ B, g x = Q.eval x)
    {y : F} (hy : y ∈ B) (hmiss : g y ≠ Q.eval y) :
    Bad k r D (fun x => x * g x) g (-y) := by
  have hcard : (D \ B).card = D.card - r - 1 := by
    rw [Finset.card_sdiff_of_subset hBD, hB]
    omega
  have hy' : y ∉ D \ B := fun h => (Finset.mem_sdiff.mp h).2 hy
  refine ⟨insert y (D \ B), Finset.insert_subset (hBD hy) Finset.sdiff_subset,
    ?_, ⟨(X - C y) * Q, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_insert_of_notMem hy', hcard]
    omega
  · apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_X_sub_C]
    exact hQ
  · intro x hx
    change x * g x + -y * g x = _
    rw [neg_mul, ← sub_eq_add_neg, ← sub_mul, eval_mul, eval_sub, eval_X, eval_C]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · simp
    · rw [hfit x hx']
  · rintro ⟨_, p, hp, heval⟩
    have heq : p = Q := by
      apply eq_of_natDegree_lt_card_of_eval_eq' p Q (D \ B)
      · intro x hx
        exact (heval x (Finset.mem_insert_of_mem hx)).symm.trans (hfit x hx)
      · omega
    exact hmiss ((heval y (Finset.mem_insert_self _ _)).trans (by rw [heq]))

/-- There exist 2r+2 distinct bad slopes, with no restriction on field
characteristic or on the locations of the evaluation points. -/
theorem lower (k r : ℕ) (D : Finset F) (hD : D.card ≤ 2*r + k)
    (hsize : r + k + 1 ≤ D.card) (hspace : 2*r + 2 ≤ D.card) :
    ∃ (f g : F → F) (Z : Finset F), Z.card = 2*r + 2 ∧
      ∀ z ∈ Z, Bad k r D f g z := by
  classical
  -- Split the domain into two blocks of size r+1 and a remainder H.
  obtain ⟨U, hUD, hU⟩ := Finset.exists_subset_card_eq
    (show r + 1 ≤ D.card by omega)
  obtain ⟨V, hVsub, hV⟩ := Finset.exists_subset_card_eq
    (show r + 1 ≤ (D \ U).card by rw [Finset.card_sdiff_of_subset hUD]; omega)
  have hVD : V ⊆ D := fun _ hx => (Finset.mem_sdiff.mp (hVsub hx)).1
  have hdis : Disjoint U V := Finset.disjoint_left.mpr
    (fun _ hu hv => (Finset.mem_sdiff.mp (hVsub hv)).2 hu)
  have hUV : U ∪ V ⊆ D := Finset.union_subset hUD hVD
  have hcount : (U ∪ V).card = 2*r + 2 := by
    rw [Finset.card_union_of_disjoint hdis, hU, hV]
    omega
  let H := D \ (U ∪ V)
  let L : F[X] := ∏ a ∈ H, (X - C a)
  have hdeg : 1 + L.natDegree < k := by
    have hL : L.natDegree = H.card :=
      natDegree_finsetProd_X_sub_C_eq_card H (fun a => a)
    rw [hL, show H.card = D.card - (U ∪ V).card from Finset.card_sdiff_of_subset hUV]
    omega
  have hroot (x : F) : L.eval x = 0 ↔ x ∈ H := by
    simp [L, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  let g : F → F := fun x => if x ∈ U then 0 else L.eval x
  refine ⟨fun x => x * g x, g, (U ∪ V).image (fun x => -x), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ neg_injective, hcount]
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    have hne : L.eval y ≠ 0 := fun h => (Finset.mem_sdiff.mp ((hroot y).mp h)).2 hy
    rcases Finset.mem_union.mp hy with hu | hv
    · -- Off U the direction polynomial is L.
      refine bad_of_block hsize hUD hU g L hdeg ?_ hu ?_
      · intro x hx
        exact ite_eq_right (Finset.mem_sdiff.mp hx).2
      · simpa [g, hu] using Ne.symm hne
    · -- Off V the direction polynomial is zero, since L vanishes on H.
      refine bad_of_block hsize hVD hV g 0 ?_ ?_ hv ?_
      · rw [natDegree_zero]
        omega
      · intro x hx
        obtain ⟨hxD, hxV⟩ := Finset.mem_sdiff.mp hx
        by_cases hxU : x ∈ U
        · simp [g, hxU]
        · have hxH : x ∈ H := Finset.mem_sdiff.mpr
            ⟨hxD, fun h => (Finset.mem_union.mp h).elim hxU hxV⟩
          simp [g, hxU, (hroot x).mpr hxH]
      · have hu : y ∉ U := (Finset.mem_sdiff.mp (hVsub hv)).2
        simpa [g, hu] using hne

end MCA
end LowerProof

section UpperTailProof
/-!
# The common error support case

Two distinct slopes recover a fixed pair of polynomials on the complement
of A. Each bad slope must then cancel a nonzero discrepancy at one point
of A, where the discrepancy determines the slope uniquely.
-/

namespace MCA

open Polynomial

variable {F : Type*} [Field F]

/-- If every chosen fit is correct off the same small set A, then at most
r+1 slopes can be bad. No common agreement set is assumed for the witnesses
in `Bad`, nor are their witnessing polynomials assumed to be the chosen fits. -/
theorem tail_bound {k r : ℕ} {D Z A : Finset F} {f g : F → F}
    (hD : 2*r + k ≤ D.card) (hbad : ∀ z ∈ Z, Bad k r D f g z)
    (hAD : A ⊆ D) (hA : A.card ≤ r) (fit : F → F[X])
    (hdeg : ∀ z ∈ Z, (fit z).natDegree < k)
    (hfit : ∀ z ∈ Z, ∀ x ∈ D, x ∉ A → f x + z * g x = (fit z).eval x) :
    Z.card ≤ r + 1 := by
  classical
  by_cases hmany : 1 < Z.card
  case neg => omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hmany
  -- Recover g by taking the difference of the fits, then solve for f.
  let Q : F[X] := C ((a - b)⁻¹) * (fit a - fit b)
  let P : F[X] := fit a - C a * Q
  have hQ : Q.natDegree < k :=
    lt_of_le_of_lt (natDegree_C_mul_le _ _)
      (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (hdeg a ha) (hdeg b hb)))
  have hP : P.natDegree < k :=
    lt_of_le_of_lt (natDegree_sub_le _ _)
      (max_lt (hdeg a ha) (lt_of_le_of_lt (natDegree_C_mul_le _ _) hQ))
  have hg (x : F) (hxD : x ∈ D) (hxA : x ∉ A) : g x = Q.eval x := by
    dsimp [Q]
    rw [eval_mul, eval_C, eval_sub, ← hfit a ha x hxD hxA, ← hfit b hb x hxD hxA,
      add_sub_add_left_eq_sub, ← sub_mul, inv_mul_cancel_left₀ (sub_ne_zero.mpr hab)]
  have hf (x : F) (hxD : x ∈ D) (hxA : x ∉ A) : f x = P.eval x := by
    dsimp [P]
    rw [eval_sub, eval_mul, eval_C, ← hfit a ha x hxD hxA, ← hg x hxD hxA,
      add_sub_cancel_right]
  have hout : D.card - r ≤ (D \ A).card := by
    rw [Finset.card_sdiff_of_subset hAD]
    omega
  -- This image has at most one slope per exceptional position.
  let slope := fun x => (P.eval x - f x) / (g x - Q.eval x)
  suffices hZ : Z ⊆ A.image slope from
    (Finset.card_le_card hZ).trans (Finset.card_image_le.trans (Nat.le_succ_of_le hA))
  intro z hz
  obtain ⟨S, hSD, hS, ⟨p, hp, hpe⟩, hnonjoint⟩ := hbad z hz
  -- The witness polynomial p is determined on the intersection, where at
  -- least |D| - 2r ≥ k positions remain.
  have heq : p = P + C z * Q := by
    apply eq_of_natDegree_lt_card_of_eval_eq' p (P + C z * Q) (S ∩ (D \ A))
    · intro x hx
      obtain ⟨hxS, hxout⟩ := Finset.mem_inter.mp hx
      obtain ⟨hxD, hxA⟩ := Finset.mem_sdiff.mp hxout
      rw [← hpe x hxS, eval_add, eval_mul, eval_C, hf x hxD hxA, hg x hxD hxA]
    · have hdeg' : (P + C z * Q).natDegree < k :=
        lt_of_le_of_lt (natDegree_add_le _ _)
          (max_lt hP (lt_of_le_of_lt (natDegree_C_mul_le _ _) hQ))
      have hsum := Finset.card_union_add_card_inter S (D \ A)
      have hunion := Finset.card_le_card
        (Finset.union_subset hSD (show D \ A ⊆ D from Finset.sdiff_subset))
      omega
  have hrel (x : F) (hx : x ∈ S) :
      f x + z * g x = P.eval x + z * Q.eval x := by
    rw [hpe x hx, heq, eval_add, eval_mul, eval_C]
  -- If the direction fit were correct on the whole witness set, the
  -- relation would force f to fit there too, contradicting badness.
  by_contra hnot
  apply hnonjoint
  have hgS (x : F) (hx : x ∈ S) : g x = Q.eval x := by
    by_contra hmiss
    have hxA : x ∈ A := by
      by_contra h
      exact hmiss (hg x (hSD hx) h)
    apply hnot
    refine Finset.mem_image.mpr ⟨x, hxA, ?_⟩
    change (P.eval x - f x) / (g x - Q.eval x) = z
    rw [div_eq_iff (sub_ne_zero.mpr hmiss), mul_sub, sub_eq_sub_iff_add_eq_add,
      add_comm (z * g x)]
    exact (hrel x hx).symm
  refine ⟨⟨P, hP, ?_⟩, ⟨Q, hQ, hgS⟩⟩
  intro x hx
  have h := hrel x hx
  rw [hgS x hx] at h
  exact add_right_cancel h

end MCA
end UpperTailProof

section ChooseProof
/-!
# Choosing received fits and discarding exceptional slopes
-/

namespace MCA

open Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

/-- Choose one low-degree polynomial for each bad slope, extending the
selection to all other slopes by the zero polynomial. -/
theorem choose_fits {k r : ℕ} {D Z : Finset F} {f g : F → F}
    (hbad : ∀ z ∈ Z, Bad k r D f g z) :
    ∃ P : F → F[X], ∀ z ∈ Z, (P z).natDegree < k ∧
      (D.filter (fun x => f x + z * g x ≠ (P z).eval x)).card ≤ r := by
  have aux (z : F) : ∃ p : F[X], z ∈ Z → p.natDegree < k ∧
      (D.filter (fun x => f x + z * g x ≠ p.eval x)).card ≤ r := by
    by_cases hz : z ∈ Z
    · obtain ⟨S, hSD, hS, ⟨p, hp, hfit⟩, _⟩ := hbad z hz
      refine ⟨p, fun _ => ⟨hp, ?_⟩⟩
      have hsub : D.filter (fun x => f x + z * g x ≠ p.eval x) ⊆ D \ S := by
        intro x hx
        obtain ⟨hxD, hm⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_sdiff.mpr ⟨hxD, fun hxS => hm (hfit x hxS)⟩
      apply le_trans (Finset.card_le_card hsub)
      rw [Finset.card_sdiff_of_subset hSD]
      omega
    · exact ⟨0, fun hz' => (hz hz').elim⟩
  exact ⟨fun z => (aux z).choose, fun z => (aux z).choose_spec⟩

/-- After excluding the roots of the nonzero polynomial `last`, all fits
are correct off E. The common support estimate controls those remaining
slopes, and the degree of `last` bounds the number excluded. -/
theorem finish {k r : ℕ} {D Z E : Finset F} {f g : F → F}
    (hD : 2*r + k ≤ D.card) (hbad : ∀ z ∈ Z, Bad k r D f g z)
    (hED : E ⊆ D) (hE : E.card ≤ r) (P : F → F[X])
    (hP : ∀ z ∈ Z, (P z).natDegree < k) (last : F[X])
    (hl : last ≠ 0) (hd : last.natDegree ≤ E.card)
    (hh : ∀ z ∈ Z, last.eval z ≠ 0 → ∀ x ∈ D, x ∉ E → f x + z * g x = (P z).eval x) :
    Z.card ≤ 2*r + 2 := by
  let B := Z.filter (fun z => last.eval z ≠ 0)
  have hBZ : B ⊆ Z := Finset.filter_subset _ _
  have htail : B.card ≤ r + 1 := by
    apply tail_bound hD (fun z hz => hbad z (hBZ hz)) hED hE P
    · exact fun z hz => hP z (hBZ hz)
    · exact fun z hz => hh z (hBZ hz) (Finset.mem_filter.mp hz).2
  have hroot (z : F) (hz : z ∈ Z \ B) : last.eval z = 0 := by
    obtain ⟨hzZ, hzB⟩ := Finset.mem_sdiff.mp hz
    by_contra hne
    exact hzB (Finset.mem_filter.mpr ⟨hzZ, hne⟩)
  have hex : (Z \ B).card ≤ last.natDegree := by
    by_contra h
    exact hl (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' last (Z \ B) hroot (by omega))
  have hcount := Finset.card_sdiff_add_card_eq_card hBZ
  omega

end MCA
end ChooseProof

section CofactorProof
/-!
# Polynomial kernel of a one-column extension

For a square matrix of linear polynomials that is invertible at one
parameter, Cramer's rule gives polynomial relations without division.
-/

open Polynomial Matrix

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

theorem cofactorDetDegree (A : Matrix ι ι (Polynomial F))
    (hA : ∀ i j, (A i j).natDegree ≤ 1) :
    A.det.natDegree ≤ Fintype.card ι := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have hprod : (∏ i : ι, A (σ i) i).natDegree ≤ Fintype.card ι := by
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : ι, (1 : ℕ) := Finset.sum_le_sum (fun i _ => hA (σ i) i)
      _ = Fintype.card ι := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]
    exact hprod
  · rw [hs, Units.neg_smul, one_smul, natDegree_neg]
    exact hprod

theorem cofactorKernel (A : Matrix ι ι (Polynomial F)) (b : ι → Polynomial F)
    (z₀ : F) (hA : ∀ i j, (A i j).natDegree ≤ 1)
    (hb : ∀ i, (b i).natDegree ≤ 1) (hrank : A.det.eval z₀ ≠ 0) :
    ∃ (V : ι → Polynomial F) (last : Polynomial F),
      (∀ j, (V j).natDegree ≤ Fintype.card ι) ∧
      last.natDegree ≤ Fintype.card ι ∧ last.eval z₀ ≠ 0 ∧
      ∀ i, (∑ j, A i j * V j) + b i * last = 0 := by
  refine ⟨A.cramer (-b), A.det, ?_, cofactorDetDegree A hA, hrank, ?_⟩
  · intro j
    rw [Matrix.cramer_apply]
    apply cofactorDetDegree
    intro i k
    by_cases he : k = j
    · subst k
      rw [Matrix.updateCol_self, Pi.neg_apply, natDegree_neg]
      exact hb i
    · rw [Matrix.updateCol_ne he]
      exact hA i k
  · intro i
    have h := congrFun (Matrix.mulVec_cramer A (-b)) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
      mul_neg] at h
    rw [h, mul_comm (b i), neg_add_cancel]
end CofactorProof

section ChartProof
/-!
# Detecting a simple locator root by differentiating two products

At one evaluation point, a locator times the square of the residual
vanishes. Its first derivative detects an error whenever the locator
has a simple root there. The formula and the slope count hold over an
arbitrary field, including characteristic two.
-/
namespace Chart
open Polynomial

variable {F : Type*} [Field F]

/-- Differentiate the product with the square of the residual, treating
the received value as a scalar. The term involving the derivative of
the fitted polynomial disappears. -/
theorem local_eq (L P : F[X]) (w y : F)
    (h : L.eval y * (w - P.eval y) = 0) :
    (L * P^2).derivative.eval y - 2*w*(L * P).derivative.eval y +
        w^2 * L.derivative.eval y = L.derivative.eval y * (w - P.eval y)^2 := by
  rw [derivative_mul, derivative_sq, derivative_mul]
  simp only [eval_add, eval_mul, eval_C, eval_pow]
  rcases mul_eq_zero.mp h with he | he
  · rw [he]
    ring
  · rw [sub_eq_zero.mp he]
    ring

/-- A degree bound at each of the two complementary factors gives a
pigeonhole principle for the marked slopes. -/
theorem force_zero (A B : F[X]) (Z : Finset F) (m : ℕ)
    (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ m + 2)
    (hZ : 2*m+2 < Z.card)
    (hAB : ∀ z ∈ Z, A.eval z * B.eval z = 0)
    (z0 : F) (hB0 : B.eval z0 ≠ 0) : A = 0 := by
  have hprod : A * B = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (A * B) Z
    · intro z hz
      rw [eval_mul]
      exact hAB z hz
    · exact lt_of_le_of_lt natDegree_mul_le (by omega)
  exact (mul_eq_zero.mp hprod).resolve_right (fun h => hB0 (by rw [h, eval_zero]))

/-- If a coordinate is an error at a marked slope where the associated
locator has a simple root, the slope polynomial of locator values there
must vanish identically. The witnesses may have different error counts. -/
theorem force (A B : F[X]) (Z : Finset F) (m : ℕ)
    (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ m + 2)
    (hZ : 2*m+2 < Z.card)
    (L P : F → F[X]) (w : F → F) (y : F)
    (hAy : ∀ z ∈ Z, A.eval z = (L z).eval y)
    (hBy : ∀ z ∈ Z, B.eval z =
      ((L z)*(P z)^2).derivative.eval y -
        2*w z*((L z)*(P z)).derivative.eval y +
          (w z)^2 * (L z).derivative.eval y)
    (herr : ∀ z ∈ Z, (L z).eval y * (w z - (P z).eval y) = 0)
    (z0 : F) (hz0 : z0 ∈ Z)
    (hd : (L z0).derivative.eval y ≠ 0) (hbad : w z0 ≠ (P z0).eval y) :
    A = 0 := by
  have hBval (z : F) (hz : z ∈ Z) :
      B.eval z = (L z).derivative.eval y * (w z - (P z).eval y)^2 :=
    (hBy z hz).trans (local_eq _ _ _ _ (herr z hz))
  refine force_zero A B Z m hA hB hZ ?_ z0 ?_
  · intro z hz
    rw [hAy z hz, hBval z hz]
    rcases mul_eq_zero.mp (herr z hz) with he | he <;> simp [he]
  · rw [hBval z0 hz0]
    exact mul_ne_zero hd (pow_ne_zero 2 (sub_ne_zero.mpr hbad))

/-- A degree-bounded nonzero locator vanishing on a full error set
has no repeated roots there, even in small characteristic. -/
theorem simple (L : F[X]) (E : Finset F) (hL : L ≠ 0)
    (hdeg : L.natDegree ≤ E.card) (hroots : ∀ x ∈ E, L.eval x = 0)
    (y : F) (hy : y ∈ E) : L.derivative.eval y ≠ 0 := by
  intro hd
  obtain ⟨T, hT⟩ := (dvd_iff_isRoot.mpr (show L.IsRoot y from hroots y hy))
  have hTne : T ≠ 0 := fun h => hL (by rw [hT, h, mul_zero])
  rw [hT, natDegree_mul (X_sub_C_ne_zero _) hTne, natDegree_X_sub_C] at hdeg
  apply hTne
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' T E
  · intro x hx
    by_cases hxy : x = y
    · subst x
      rw [hT, derivative_mul] at hd
      simpa [eval_add, eval_mul, eval_sub, derivative_X_sub_C] using hd
    · have he := hroots x hx
      rw [hT, eval_mul, eval_sub, eval_X, eval_C] at he
      exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hxy)
  · omega


private theorem residual_derivative (L P : F[X]) (w y : F) :
    (L * (P - C w)^2).derivative.eval y =
    (L * P^2).derivative.eval y - 2*w*(L * P).derivative.eval y +
        w^2 * L.derivative.eval y := by
  simp only [derivative_mul, derivative_sq, derivative_sub, derivative_C,
    eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_zero]
  ring

/-- Interpolate the single squared residual centered at the received
value at y. The derivative at y is a polynomial in the slope of degree
at most two higher than the locator degree in that variable. -/
theorem detector_general [DecidableEq F] (D Z : Finset F) (m : ℕ)
    (L A P : F → F[X]) (f g : F → F)
    (hA : ∀ x ∈ D, (A x).natDegree ≤ m)
    (hAL : ∀ x ∈ D, ∀ z : F, (A x).eval z = (L z).eval x)
    (hdeg : ∀ z ∈ Z, (L z).natDegree + 2 * (P z).natDegree < D.card)
    (herr : ∀ z ∈ Z, ∀ x ∈ D, (L z).eval x * (f x + z * g x - (P z).eval x) = 0)
    (y : F) : ∃ B : F[X], B.natDegree ≤ m + 2 ∧
      ∀ z ∈ Z, B.eval z = ((L z)*(P z)^2).derivative.eval y -
        2*(f y + z * g y)*((L z)*(P z)).derivative.eval y +
          (f y + z * g y)^2 * (L z).derivative.eval y := by
  let W : F → F[X] := fun x => C (f x) + X * C (g x)
  have hW (x : F) : (W x).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    simp only [natDegree_C, max_le_iff]
    exact ⟨by decide, (natDegree_mul_C_le _ _).trans (by simp)⟩
  refine ⟨∑ x ∈ D, C ((Lagrange.basis D id x).derivative.eval y) *
    (A x * (W x - W y)^2), ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro x hx
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans
    exact Nat.add_le_add (hA x hx)
      (natDegree_pow_le.trans (Nat.mul_le_mul_left 2
        ((natDegree_sub_le _ _).trans (max_le (hW x) (hW y)))))
  · intro z hz
    let w : F → F := fun x => f x + z * g x
    have hq : L z * (P z - C (w y))^2 =
        Lagrange.interpolate D id
          (fun x => (L z).eval x * (w x - w y)^2) := by
      apply Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _)
      · apply lt_of_le_of_lt degree_le_natDegree
        apply WithBot.coe_lt_coe.mpr
        refine lt_of_le_of_lt natDegree_mul_le ?_
        apply lt_of_le_of_lt _ (hdeg z hz)
        apply Nat.add_le_add_left
        apply natDegree_pow_le.trans
        apply Nat.mul_le_mul_left
        apply (natDegree_sub_le _ _).trans
        simp
      · intro x hx
        simp only [id, eval_mul, eval_pow, eval_sub, eval_C]
        rcases mul_eq_zero.mp (herr z hz x hx) with hl | hw
        · simp [hl]
        · have : w x = (P z).eval x := sub_eq_zero.mp hw
          rw [this]
    rw [← residual_derivative, show f y + z * g y = w y from rfl, hq,
      Lagrange.interpolate_apply, derivative_sum, eval_finsetSum, eval_finsetSum]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [derivative_C_mul, eval_mul, eval_C, eval_pow, eval_sub, eval_add,
      hAL x hx, W, w, eval_X]
    ring

/-- Use the numerical inequality ensuring interpolation of the square. -/
theorem detector [DecidableEq F] (k r : ℕ) (D Z : Finset F)
    (ht : 2*k + r ≤ D.card + 1) (_hD : 2*r + k ≤ D.card) (m : ℕ) (hm : m ≤ r)
    (L A P : F → F[X]) (f g : F → F)
    (hA : ∀ x ∈ D, (A x).natDegree ≤ m)
    (hAL : ∀ x ∈ D, ∀ z : F, (A x).eval z = (L z).eval x)
    (hL : ∀ z ∈ Z, (L z).natDegree ≤ m)
    (hP : ∀ z ∈ Z, (P z).natDegree < k)
    (herr : ∀ z ∈ Z, ∀ x ∈ D, (L z).eval x * (f x + z * g x - (P z).eval x) = 0)
    (y : F) : ∃ B : F[X], B.natDegree ≤ m + 2 ∧
      ∀ z ∈ Z, B.eval z = ((L z)*(P z)^2).derivative.eval y -
        2*(f y + z * g y)*((L z)*(P z)).derivative.eval y +
          (f y + z * g y)^2 * (L z).derivative.eval y := by
  apply detector_general D Z m L A P f g hA hAL _ herr y
  intro z hz
  have := hL z hz
  have := hP z hz
  omega


/-- Every error at a marked slope with a full, nonzero locator is a
common locator root. -/
theorem force_full [DecidableEq F] (k r : ℕ) (D Z : Finset F)
    (ht : 2*k + r ≤ D.card + 1) (hD : 2*r + k ≤ D.card) (m : ℕ) (hm : m ≤ r)
    (L A P : F → F[X]) (f g : F → F)
    (hA : ∀ x ∈ D, (A x).natDegree ≤ m)
    (hAL : ∀ x ∈ D, ∀ z : F, (A x).eval z = (L z).eval x)
    (hL : ∀ z ∈ Z, (L z).natDegree ≤ m)
    (hP : ∀ z ∈ Z, (P z).natDegree < k)
    (herr : ∀ z ∈ Z, ∀ x ∈ D, (L z).eval x * (f x + z * g x - (P z).eval x) = 0)
    (hZ : 2*m+2 < Z.card) (z0 : F) (hz0 : z0 ∈ Z) (hne : L z0 ≠ 0)
    (E : Finset F) (hED : E ⊆ D) (hcard : m ≤ E.card)
    (hbad : ∀ x ∈ E, f x + z0 * g x ≠ (P z0).eval x)
    (y : F) (hy : y ∈ E) : A y = 0 := by
  obtain ⟨B, hB, hBy⟩ := detector k r D Z ht hD m hm L A P f g hA hAL hL hP herr y
  refine force (A y) B Z m (hA y (hED hy)) hB hZ L P (fun z => f y + z * g y)
    y (fun z _ => hAL y (hED hy) z) hBy
    (fun z hz => herr z hz y (hED hy)) z0 hz0 ?_ (hbad y hy)
  apply simple (L z0) E hne ((hL z0 hz0).trans hcard) _ y hy
  intro x hx
  exact (mul_eq_zero.mp (herr z0 hz0 x (hED hx))).resolve_right
    (sub_ne_zero.mpr (hbad x hx))

end Chart
end ChartProof

section MomentProof
/-!
The locator matrix is written in the Lagrange basis of a largest error support.
On the chosen slope the square block is diagonal with nonzero diagonal entries.
The row equations force every error root, even on a rank-deficient slope.
-/
namespace MCA
open Polynomial
noncomputable section
variable {F : Type*} [Field F] [DecidableEq F]

def wt (D : Finset F) (x : F) : F := Lagrange.nodalWeight D id x

def basic (E : Finset F) (i : E) : F[X] := Lagrange.basis E id i.val

def moment (D : Finset F) (f g : F → F) (U V : F[X]) : F[X] :=
  ∑ x ∈ D, C (wt D x * U.eval x * V.eval x) * (C (f x) + X * C (g x))

def errors (D : Finset F) (f g : F → F) (p : F[X]) (z : F) :=
  D.filter fun x => f x + z * g x ≠ p.eval x

theorem wt_ne {D : Finset F} {x : F} (hx : x ∈ D) : wt D x ≠ 0 :=
  Lagrange.nodalWeight_ne_zero (v := id) ((Set.injOn_id _)) hx

omit [DecidableEq F] in
theorem small_degree {p : F[X]} {a : ℕ} (hp : p.natDegree < a) :
    p.degree < (a : WithBot ℕ) :=
  lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hp)

theorem wt_sum (D : Finset F) (p : F[X]) (hp : p.natDegree < D.card - 1) :
    ∑ x ∈ D, wt D x * p.eval x = 0 := by
  have he := Lagrange.coeff_eq_sum (s := D) (v := id) (Set.injOn_id _)
    (P := p) (small_degree (by omega))
  rw [coeff_eq_zero_of_natDegree_lt hp] at he
  simpa only [wt, Lagrange.nodalWeight, Finset.prod_inv_distrib, id_eq, div_eq_mul_inv,
    mul_comm] using he.symm

theorem basic_degree (E : Finset F) (i : E) :
    (basic E i).natDegree = E.card - 1 :=
  Lagrange.natDegree_basis (v := id) (Set.injOn_id _) i.property

theorem moment_degree (D : Finset F) (f g : F → F) (U V : F[X]) :
    (moment D f g U V).natDegree ≤ 1 := by
  apply natDegree_sum_le_of_forall_le
  intro x _
  apply le_trans (natDegree_C_mul_le _ _)
  apply natDegree_add_le_of_degree_le
  · simp
  · exact le_trans (natDegree_mul_C_le _ _) (by simp)

theorem eval_moment (D : Finset F) (f g : F → F) (U V : F[X]) (z : F) :
    (moment D f g U V).eval z =
    ∑ x ∈ D, wt D x * U.eval x * V.eval x * (f x + z * g x) := by
  simp only [moment, eval_finsetSum, eval_mul, eval_add, eval_C, eval_X]

theorem moment_errors {k r : ℕ} {D : Finset F} {f g : F → F} {U V p : F[X]} {z : F}
    (hD : 2*r + k ≤ D.card) (hp : p.natDegree < k)
    (hU : U.natDegree < r) (hV : V.natDegree ≤ r) :
    (moment D f g U V).eval z =
    ∑ x ∈ errors D f g p z, wt D x * U.eval x * V.eval x * (f x + z*g x - p.eval x) := by
  have h := wt_sum D (U*V*p) (by
    have h1 := natDegree_mul_le (p := U) (q := V)
    have h2 := natDegree_mul_le (p := U*V) (q := p)
    omega)
  simp only [eval_mul, ← mul_assoc] at h
  have hsub : errors D f g p z ⊆ D := Finset.filter_subset _ _
  rw [eval_moment, Finset.sum_subset hsub]
  · simp only [mul_sub, Finset.sum_sub_distrib, h, sub_zero]
  · intro x hx hn
    have eq : f x + z * g x = p.eval x := by
      by_contra hne
      exact hn (Finset.mem_filter.mpr ⟨hx, hne⟩)
    rw [eq, sub_self, mul_zero]

theorem diag_eval {k r : ℕ} {D E : Finset F} {f g : F → F} {p : F[X]} {z : F}
    (hD : 2*r + k ≤ D.card) (hp : p.natDegree < k)
    (hE : E = errors D f g p z) (hle : E.card ≤ r) (i j : E) :
    (moment D f g (basic E i) (basic E j)).eval z =
    if i = j then wt D i * (f i + z * g i - p.eval i.val) else 0 := by
  have hi : 0 < E.card := Finset.card_pos.mpr ⟨i, i.property⟩
  rw [moment_errors hD hp (by rw [basic_degree]; omega) (by rw [basic_degree]; omega), ← hE]
  rw [Finset.sum_eq_single_of_mem i.val i.property]
  · have h1 : (basic E i).eval i.val = 1 :=
      Lagrange.eval_basis_self (v := id) (Set.injOn_id _) i.property
    by_cases hij : i = j
    · subst j
      simp [h1]
    · have h2 : (basic E j).eval i.val = 0 :=
        Lagrange.eval_basis_of_ne (v := id) (fun h => hij (Subtype.ext h.symm)) i.property
      simp [hij,h2]
  · intro x hx hn
    have h0 : (basic E i).eval x = 0 :=
      Lagrange.eval_basis_of_ne (v := id) (Ne.symm hn) hx
    simp [h0]

def gram (D E : Finset F) (f g : F → F) : Matrix E E F[X] :=
  Matrix.of (fun i j => moment D f g (basic E i) (basic E j))

theorem gram_ne {k r : ℕ} {D E : Finset F} {f g : F → F} {p : F[X]} {z : F}
    (hD : 2*r + k ≤ D.card) (hp : p.natDegree < k)
    (hE : E = errors D f g p z) (hle : E.card ≤ r) :
    (gram D E f g).det.eval z ≠ 0 := by
  let w : E → F := fun i => wt D i * (f i + z * g i - p.eval i.val)
  have he : (evalRingHom z).mapMatrix (gram D E f g) = Matrix.diagonal w := by
    ext i j
    change (moment D f g (basic E i) (basic E j)).eval z = _
    rw [diag_eval hD hp hE hle]
    by_cases hij : i = j
    · subst j; simp [w]
    · simp [hij]
  change (evalRingHom z) (gram D E f g).det ≠ 0
  rw [RingHom.map_det, he, Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hi : i.val ∈ errors D f g p z := (Finset.ext_iff.mp hE _) |>.mp i.property
  obtain ⟨hx, hne⟩ := Finset.mem_filter.mp hi
  exact mul_ne_zero (wt_ne hx) (sub_ne_zero.mpr hne)

end
end MCA
end MomentProof

section RootsProof
/-!
# Forcing all actual error locations to be roots

The actual error set can be smaller than the set used for the
cofactor calculation. Interpolate each of the new Lagrange basis
elements in the original basis before applying the moment equations.
-/
namespace MCA
open Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

theorem moment_of_basis {D E : Finset F} {f g : F → F} {L U : F[X]} {z : F}
    (hU : U.natDegree < E.card)
    (heq : ∀ i : E, (moment D f g (basic E i) L).eval z = 0) :
    (moment D f g U L).eval z = 0 := by
  have hint : U = ∑ i ∈ E, C (U.eval i) * Lagrange.basis E id i := by
    simpa only [Lagrange.interpolate_apply, id_eq] using
      (Lagrange.eq_interpolate (v := id) (s := E) (Set.injOn_id _) (small_degree hU))
  calc
    _ = ∑ i ∈ E, U.eval i * (moment D f g (Lagrange.basis E id i) L).eval z := by
      rw [eval_moment]
      conv_lhs => rw [hint]
      simp only [eval_moment, eval_finsetSum, eval_mul, eval_C, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact mul_eq_zero_of_right _ (heq ⟨i, hi⟩)

theorem root_force {k r : ℕ} {D E : Finset F} {f g : F → F} {p L : F[X]} {z : F}
    (hD : 2*r + k ≤ D.card) (hp : p.natDegree < k)
    (hE : E.card ≤ r) (hL : L.natDegree ≤ E.card)
    (hs : (errors D f g p z).card ≤ E.card)
    (heq : ∀ i : E, (moment D f g (basic E i) L).eval z = 0) :
    ∀ x ∈ D, L.eval x * (f x + z*g x - p.eval x) = 0 := by
  intro x hx
  by_cases hsame : f x + z*g x = p.eval x
  · rw [hsame, sub_self, mul_zero]
  let S := errors D f g p z
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hx, hsame⟩
  let U := basic S ⟨x, hxS⟩
  have hU : U.natDegree < E.card := by
    have hpos := Finset.card_pos.mpr (show S.Nonempty from ⟨x,hxS⟩)
    change S.card ≤ E.card at hs
    dsimp only [U]
    rw [basic_degree]
    omega
  have h := moment_of_basis hU heq
  rw [moment_errors hD hp (hU.trans_le hE) (hL.trans hE)] at h
  rw [Finset.sum_eq_single_of_mem x hxS] at h
  · have hone : U.eval x = 1 :=
      Lagrange.eval_basis_self (v := id) (Set.injOn_id _) hxS
    rw [hone, mul_one, mul_assoc] at h
    exact (mul_eq_zero.mp h).resolve_left (wt_ne hx)
  · intro y hy hne
    have hzero : U.eval y = 0 :=
      Lagrange.eval_basis_of_ne (v := id) (Ne.symm hne) hy
    simp only [hzero, mul_zero, zero_mul]

end MCA
end RootsProof

section LocatorProof
/-!
The locator has two equivalent polynomial views. In the first, the challenge
is fixed. In the second, one coordinate is fixed. Cramer's rule supplies the
degree bound in the challenge and a leading coefficient that is not identically zero.
-/
namespace MCA
open Polynomial
noncomputable section
variable {F : Type*} [Field F] [DecidableEq F]

def loc (E : Finset F) (V : E → F[X]) (c : F[X]) (z : F) : F[X] :=
  (∑ i : E, C ((V i).eval z) * basic E i) +
      C (c.eval z) * Lagrange.nodal E id

def locAt (E : Finset F) (V : E → F[X]) (c : F[X]) (x : F) : F[X] :=
  (∑ i : E, V i * C ((basic E i).eval x)) +
      c * C ((Lagrange.nodal E id).eval x)

theorem eval_locAt (E : Finset F) (V : E → F[X]) (c : F[X]) (x z : F) :
    (locAt E V c x).eval z = (loc E V c z).eval x := by
  simp only [locAt,loc,eval_add,eval_finsetSum,eval_mul,eval_C]

theorem degree_locAt (E : Finset F) (V : E → F[X]) (c : F[X])
    (hV : ∀ i, (V i).natDegree ≤ E.card) (hc : c.natDegree ≤ E.card) (x : F) :
    (locAt E V c x).natDegree ≤ E.card := by
  apply natDegree_add_le_of_degree_le
  · apply natDegree_sum_le_of_forall_le
    exact fun i _ => (natDegree_mul_C_le _ _).trans (hV i)
  · exact (natDegree_mul_C_le _ _).trans hc

theorem degree_loc (E : Finset F) (V : E → F[X]) (c : F[X]) (z : F) :
    (loc E V c z).natDegree ≤ E.card := by
  apply natDegree_add_le_of_degree_le
  · apply natDegree_sum_le_of_forall_le
    intro i _
    apply le_trans (natDegree_C_mul_le _ _)
    rw [basic_degree]; omega
  · apply le_trans (natDegree_C_mul_le _ _)
    rw [Lagrange.natDegree_nodal]

theorem coeff_loc (E : Finset F) (V : E → F[X]) (c : F[X]) (z : F) :
    (loc E V c z).coeff E.card = c.eval z := by
  have he : ∀ i : E, (basic E i).coeff E.card = 0 := by
    intro i
    apply coeff_eq_zero_of_natDegree_lt
    have : E.card > 0 := Finset.card_pos.mpr ⟨_,i.property⟩
    rw [basic_degree]
    omega
  have hl : (Lagrange.nodal E id).coeff E.card = 1 := by
    have h := Lagrange.nodal_monic (s := E) (v := id)
    rw [Monic,leadingCoeff,Lagrange.natDegree_nodal] at h
    exact h
  simp only [loc, coeff_add, finsetSum_coeff, coeff_C_mul, he, mul_zero,
    Finset.sum_const_zero, hl, mul_one, zero_add]

theorem loc_ne_zero (E : Finset F) (V : E → F[X]) (c : F[X]) (z : F)
    (hne : c.eval z ≠ 0) : loc E V c z ≠ 0 := by
  intro h
  apply hne
  rw [← coeff_loc E V c z, h, coeff_zero]

theorem loc_equation (D E : Finset F) (f g : F → F)
    (V : E → F[X]) (c : F[X]) (U : F[X])
    (h : (∑ j : E, moment D f g U (basic E j) * V j) +
       moment D f g U (Lagrange.nodal E id) * c = 0) (z : F) :
    (moment D f g U (loc E V c z)).eval z = 0 := by
  have hh := congrArg (fun p : F[X] => p.eval z) h
  simp only [eval_add,eval_finsetSum,eval_mul,eval_moment,eval_zero] at hh
  rw [eval_moment]
  refine Eq.trans ?_ hh
  simp only [loc,eval_add,eval_finsetSum,eval_mul,eval_C]
  have dist (a b c d : F) : a * (b+c) * d = a*b*d + a*c*d := by ring
  conv_lhs => simp only [Finset.sum_mul, Finset.mul_sum, dist, Finset.sum_add_distrib]
  conv_rhs => simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := D)]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro x _
    ring
  · apply Finset.sum_congr rfl
    intro x _
    ring

theorem locator {k r : ℕ} {D E : Finset F} {f g : F → F} {p : F[X]} {z0 : F}
    (hD : 2*r + k ≤ D.card) (hp : p.natDegree < k)
    (hE : E = errors D f g p z0) (hle : E.card ≤ r) :
    ∃ (L A : F → F[X]) (c : F[X]),
       (∀ z, (L z).natDegree ≤ E.card) ∧ (∀ x, (A x).natDegree ≤ E.card) ∧
       (∀ x z, (A x).eval z = (L z).eval x) ∧
       c.natDegree ≤ E.card ∧ c.eval z0 ≠ 0 ∧ (∀ z, c.eval z ≠ 0 → L z ≠ 0) ∧
       (∀ z, ∀ i : E, (moment D f g (basic E i) (L z)).eval z = 0) := by
  let b : E → F[X] := fun i => moment D f g (basic E i) (Lagrange.nodal E id)
  obtain ⟨V,c,hV,hc,hc0,h⟩ := cofactorKernel (gram D E f g) b z0
    (fun i j => moment_degree _ _ _ _ _) (fun i => moment_degree _ _ _ _ _)
    (gram_ne hD hp hE hle)
  rw [Fintype.card_coe] at hV hc
  exact ⟨loc E V c,locAt E V c,c,degree_loc E V c,
      degree_locAt E V c hV hc,eval_locAt E V c,hc,hc0,loc_ne_zero E V c,
      fun z i => loc_equation D E f g V c (basic E i) (h i) z⟩

end
end MCA
end LocatorProof

section CombineProof
namespace MCA
open Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

/-- A locator through a full error set has no other zeros, unless the
locator polynomial itself specializes to zero. -/
theorem by_locator {k r : ℕ} {D Z E : Finset F} {f g : F → F}
    (ht : 2*k + r ≤ D.card + 1) (hD : 2*r + k ≤ D.card) (hbad : ∀ z ∈ Z, Bad k r D f g z)
    (hED : E ⊆ D) (hE : E.card ≤ r) (P : F → F[X])
    (hP : ∀ z ∈ Z, (P z).natDegree < k) (last : F[X])
    (hd : last.natDegree ≤ E.card) (L A : F → F[X])
    (hA : ∀ x ∈ D, (A x).natDegree ≤ E.card)
    (hAL : ∀ x ∈ D, ∀ z : F, (A x).eval z = (L z).eval x)
    (hL : ∀ z ∈ Z, (L z).natDegree ≤ E.card)
    (herr : ∀ z ∈ Z, ∀ x ∈ D, (L z).eval x * (f x + z * g x - (P z).eval x) = 0)
    (hgood : ∀ z ∈ Z, last.eval z ≠ 0 → L z ≠ 0)
    (z₀ : F) (hz₀ : z₀ ∈ Z) (h₀ : last.eval z₀ ≠ 0)
    (hmis : ∀ x ∈ E, f x + z₀ * g x ≠ (P z₀).eval x) :
    Z.card ≤ 2*r + 2 := by
  by_cases hsmall : Z.card ≤ 2*r + 2
  · exact hsmall
  have hzero := Chart.force_full k r D Z ht hD E.card hE L A P f g hA hAL hL hP
    herr (by omega) z₀ hz₀ (hgood z₀ hz₀ h₀) E hED le_rfl hmis
  apply finish hD hbad hED hE P hP last (fun h => h₀ (by rw [h, eval_zero])) hd
  intro z hz hlast x hxD hxE
  by_contra hne
  apply hgood z hz hlast
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (L z) (insert x E)
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyE
    · exact (mul_eq_zero.mp (herr z hz _ hxD)).resolve_right (sub_ne_zero.mpr hne)
    · rw [← hAL y (hED hyE) z, hzero y hyE, eval_zero]
  · rw [Finset.card_insert_of_notMem hxE]
    exact Nat.lt_succ_of_le (hL z hz)

end MCA
end CombineProof

section ExactProof
/-!
# Exact worst-case number of exceptional slopes

For a domain of k+2r points, we show that the maximum is exactly 2r+2
whenever 2 ≤ k ≤ r+1. The upper bound holds for larger domains as well
under the two separate degree inequalities.
-/
namespace MCA
open Polynomial
variable {F : Type*} [Field F]

theorem upper {k r : ℕ} {D Z : Finset F} {f g : F → F}
    (ht : 2*k + r ≤ D.card + 1) (hD : 2*r + k ≤ D.card) (hbad : ∀ z ∈ Z, Bad k r D f g z) :
    Z.card ≤ 2*r + 2 := by
  classical
  by_cases hz : Z.Nonempty
  · obtain ⟨P, hp⟩ := choose_fits (k := k) (r := r) hbad
    obtain ⟨z0, hz0, hmax⟩ := Z.exists_max_image
      (fun z => (errors D f g (P z) z).card) hz
    let E := errors D f g (P z0) z0
    have hE : E.card ≤ r := (hp z0 hz0).2
    have hED : E ⊆ D := Finset.filter_subset _ _
    obtain ⟨L,A,c,hL,hA,hAL,hc,hc0,hne,heq⟩ :=
      locator (f := f) (g := g) (z0 := z0) hD (hp z0 hz0).1 rfl hE
    have herr : ∀ z ∈ Z, ∀ x ∈ D, (L z).eval x * (f x + z * g x - (P z).eval x) = 0 := by
      intro z hz'
      exact root_force hD (hp z hz').1 hE (hL z) (hmax z hz') (heq z)
    exact by_locator ht hD hbad hED hE P (fun z hz' => (hp z hz').1) c hc L A
      (fun x _ => hA x) (fun x _ => hAL x) (fun z _ => hL z)
      herr (fun z _ => hne z) z0 hz0 hc0
      (fun _ hx => (Finset.mem_filter.mp hx).2)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hz, Finset.card_empty]
    exact Nat.zero_le _

/-- The exact value in cardinal form, over arbitrary fields. -/
theorem exact_count (k r : ℕ) (D : Finset F) (ht : 2 ≤ k ∧ k ≤ r+1) (hD : D.card = 2*r + k) :
    (∀ (f g : F → F) (Z : Finset F), (∀ z ∈ Z, Bad k r D f g z) → Z.card ≤ 2*r + 2) ∧
    (∃ (f g : F → F) (Z : Finset F), Z.card = 2*r + 2 ∧ ∀ z ∈ Z, Bad k r D f g z) :=
  ⟨fun _ _ _ hb => upper (k := k) (r := r) (by omega) (by omega) hb, lower k r D (by omega) (by omega) (by omega)⟩

/-- For finite fields, this is exactly the numerator of the MCA error with
denominator |F|. The supremum over received pairs is attained. -/
theorem finite_count [Fintype F] (k r : ℕ) (D : Finset F) (ht : 2 ≤ k ∧ k ≤ r+1)
    (hD : D.card = 2*r + k) :
    IsGreatest {c : ℕ | ∃ f g : F → F, c = Nat.card {z : F // Bad k r D f g z}} (2*r+2) := by
  classical
  let S := fun f g : F → F => Finset.univ.filter (Bad k r D f g)
  have he (f g : F → F) : Nat.card {z : F // Bad k r D f g z} = (S f g).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hu (f g : F → F) : (S f g).card ≤ 2*r+2 :=
    upper (f := f) (g := g) (k := k) (r := r) (by omega) (by omega) fun _ hz => (Finset.mem_filter.mp hz).2
  constructor
  · obtain ⟨f,g,Z,hc,hb⟩ := lower k r D (by omega) (by omega) (by omega)
    refine ⟨f,g,?_⟩
    rw [he]
    apply le_antisymm _ (hu f g)
    rw [← hc]
    exact Finset.card_le_card (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z,hb z hz⟩)
  · rintro _ ⟨f,g,rfl⟩
    rw [he]
    exact hu f g

end MCA
end ExactProof

section ThresholdProof
/-!
# An exact family of target-error thresholds

The predicate BelowTarget works in integers. For uniform z, a failure
probability at most 2^(-128) means the number of exceptional z is at most
the field order divided by 2^128, rounded down.
-/
namespace MCA
variable {F : Type*} [Field F]

theorem Bad.mono {D : Finset F} {k r s : ℕ} {f g : F → F} {z : F}
    (hb : Bad k r D f g z) (hrs : r ≤ s) : Bad k s D f g z := by
  obtain ⟨S,hS,hs,hw⟩ := hb
  exact ⟨S,hS,by omega,hw⟩

def Within (k s : ℕ) (D : Finset F) (B : ℕ) : Prop :=
  ∀ (f g : F → F) (Z : Finset F), (∀ z ∈ Z, Bad k s D f g z) → Z.card ≤ B

theorem threshold (k r B : ℕ) (D : Finset F)
    (hk : 4 ≤ k) (hkr : k ≤ r+1) (hD : D.card = 2*r+k)
    (hB : 2*r+2 ≤ B) (hB' : B < 2*r+4) (s : ℕ) :
    Within k s D B ↔ s ≤ r := by
  constructor
  · intro h
    by_contra hs
    obtain ⟨f,g,Z,hc,hbad⟩ := lower k (r+1) D (by omega) (by omega) (by omega)
    have hcard := h f g Z (fun z hz => (hbad z hz).mono (by omega))
    omega
  · intro hs f g Z hb
    exact ((exact_count k r D ⟨by omega,hkr⟩ hD).1 f g Z
      (fun z hz => (hb z hz).mono hs)).trans hB

variable [Fintype F]

def BelowTarget (k s : ℕ) (D : Finset F) : Prop :=
  ∀ f g : F → F, Nat.card {z : F // Bad k s D f g z} * 2^128 ≤ Fintype.card F

theorem target_iff (k s : ℕ) (D : Finset F) :
    BelowTarget k s D ↔ Within k s D (Fintype.card F / 2^128) := by
  classical
  have he (f g : F → F) :
      Nat.card {z : F // Bad k s D f g z} = (Finset.univ.filter (Bad k s D f g)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have pos : 0 < (2:ℕ)^128 := by decide
  constructor
  · intro h f g Z hb
    have hm := (Nat.le_div_iff_mul_le pos).mpr (h f g)
    rw [he] at hm
    exact (Finset.card_le_card fun z hz =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ z,hb z hz⟩).trans hm
  · intro h f g
    rw [he]
    apply (Nat.le_div_iff_mul_le pos).mp
    exact h f g _ (fun z hz => (Finset.mem_filter.mp hz).2)

theorem threshold128 (k r : ℕ) (D : Finset F) (hk : 4 ≤ k)
    (hkr : k ≤ r+1) (hD : D.card = 2*r+k)
    (hB : 2*r+2 ≤ Fintype.card F / 2^128)
    (hB' : Fintype.card F / 2^128 < 2*r+4) (s : ℕ) :
    BelowTarget k s D ↔ s ≤ r := by
  rw [target_iff]
  exact threshold k r _ D hk hkr hD hB hB' s

theorem quarter (t : ℕ) (D : Finset F) (ht : 0 < t) (hD : D.card = 8*t) :
    IsGreatest {c : ℕ | ∃ f g : F → F, c = Nat.card {z : F // Bad (2*t) (3*t) D f g z}}
      (6*t+2) := by
  have h := finite_count (2*t) (3*t) D (by omega) (by omega)
  rwa [show 2*(3*t)+2=6*t+2 by omega] at h

end MCA
end ThresholdProof

#print axioms MCA.upper
#print axioms MCA.lower
#print axioms MCA.exact_count
#print axioms MCA.finite_count
#print axioms MCA.quarter
#print axioms MCA.threshold128
