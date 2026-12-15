import ReedSolomonMCA

/-!
# Exact counts through half the redundancy
Private AI-authored research draft, 12 December 2026.
Two extra moments yield a cubic divisibility statement. Cancellation
before specialization reduces the locator degree and avoids discarding
any slope. See count_curve, quarter_curve and sweep.
-/

section ShiftDetProof
/-!
# A shifted determinant with a distinguished column

The distinguished column of H is a scalar multiple of b. Extracting this
scalar leaves a copy of b, so the rank-one update in every other column
can be removed without division. The resulting determinant follows from
the kernel relation for G.
-/

namespace MCA

open Matrix

/-- A ring identity that also works when the kernel coordinate d vanishes. -/
theorem shift_det_ring {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (G H : Matrix I I R) (b v t l : I → R) (d : R) (y : I)
    (hl : l y = 0) (he : ∀ i j, H i j = G i j * l j + b i * t j)
    (hv : ∀ i, (∑ j, G i j * v j) + b i * d = 0) :
    d * H.det = -(v y) * t y * (∏ j ∈ Finset.univ.erase y, l j) * G.det := by
  have hcol : (fun i => H i y) = t y • b := by
    funext i
    rw [he, hl, mul_zero, zero_add, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hH : H.det = t y * (H.updateCol y b).det := by
    calc
      _ = (H.updateCol y (fun i => H i y)).det := by rw [updateCol_eq_self]
      _ = _ := by rw [hcol, det_updateCol_smul]
  -- Give the distinguished column scale 1 while all other scales remain l.
  let B := (G.updateCol y b) * diagonal (Function.update l y 1)
  have hBy (i : I) : B i y = b i := by
    dsimp [B]
    rw [mul_diagonal, Function.update_self, updateCol_self, mul_one]
  have hclear : (H.updateCol y b).det = B.det := by
    rw [← det_transpose, ← det_transpose B]
    apply det_eq_of_forall_row_eq_smul_add_const (Function.update t y 0) y
      (Function.update_self _ _ _)
    intro j i
    rw [transpose_apply, transpose_apply, transpose_apply, hBy]
    by_cases hj : j = y
    · subst j
      rw [updateCol_self, hBy, Function.update_self, zero_mul, add_zero]
    · rw [updateCol_ne hj, he, Function.update_of_ne hj]
      dsimp [B]
      rw [mul_diagonal, updateCol_ne hj, Function.update_of_ne hj, mul_comm (t j)]
  have hB : B.det =
      (G.updateCol y b).det * (∏ j ∈ Finset.univ.erase y, l j) := by
    dsimp [B]
    rw [det_mul, det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ y),
      Function.update_self, one_mul, Finset.prod_update_of_notMem (Finset.univ.notMem_erase y)]
  -- The kernel equation writes d times b as a linear combination of G's columns.
  have hdb : d • b = (fun i => ∑ j, (-v j) • G i j) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
    rw [eq_neg_iff_add_eq_zero, add_comm, mul_comm d]
    simpa only [mul_comm] using hv i
  have hG : d * (G.updateCol y b).det = -(v y) * G.det := by
    rw [← det_updateCol_smul, hdb, det_updateCol_sum G y (fun j => -v j), smul_eq_mul]
  rw [hH, hclear, hB]
  calc
    _ = (d * (G.updateCol y b).det) * t y * (∏ j ∈ Finset.univ.erase y, l j) := by ring
    _ = _ := by rw [hG]; ring

end MCA
end ShiftDetProof

section ShiftMomentsProof
/-!
# Shifted moments of a locator

Multiplying a Lagrange basis element by X-y gives a scalar multiple
of that element plus a multiple of the nodal polynomial. The first
three shifts vanish on a locator when two additional coordinates
are available in the degree bound.
-/

namespace MCA
open Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

noncomputable def shifted (D E : Finset F) (f g : F → F) (y : E) (a : ℕ)
    (i : E) (V : F[X]) : F[X] :=
  moment D f g ((X - C y.val)^a * basic E i) V

private theorem shift_basic (E : Finset F) (j : E) (x y : F) :
    (x - y) * (basic E j).eval x =
      (basic E j).eval x * (j.val - y) +
        (Lagrange.nodal E id).eval x * wt E j.val := by
  unfold basic wt
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div j.property,
    ← Lagrange.nodal_erase_eq_nodal_div j.property,
    Lagrange.nodal_eq_mul_nodal_erase j.property]
  simp only [eval_mul, eval_C, eval_sub, eval_X, id_eq]
  ring

theorem shift_recur (D E : Finset F) (f g : F → F) (y : E) (a : ℕ) (i j : E) :
    shifted D E f g y (a+1) i (basic E j) =
      shifted D E f g y a i (basic E j) * C (j.val - y.val) +
      shifted D E f g y a i (Lagrange.nodal E id) * C (wt E j.val) := by
  simp only [shifted, moment, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow, pow_succ]
  have he :
      wt D x * ((x - y.val)^a * (x - y.val) * (basic E i).eval x) * (basic E j).eval x =
      wt D x * ((x - y.val)^a * (basic E i).eval x) * (basic E j).eval x * (j.val - y.val) +
      wt D x * ((x - y.val)^a * (basic E i).eval x) *
          (Lagrange.nodal E id).eval x * wt E j.val := by
    rw [show wt D x * ((x - y.val)^a * (x - y.val) * (basic E i).eval x) * (basic E j).eval x =
      wt D x * ((x - y.val)^a * (basic E i).eval x) * ((x - y.val) * (basic E j).eval x)
      by ring, shift_basic]
    ring
  rw [he]
  simp only [map_add, map_mul]
  ring

theorem shift_zero {D E : Finset F} {f g : F → F} {k : ℕ} {z : F} {L p : F[X]}
    (hn : 2*E.card+k+2 ≤ D.card) (hp : p.natDegree < k) (hL : L.natDegree ≤ E.card)
    (herr : ∀ x ∈ D, L.eval x * (f x + z*g x - p.eval x) = 0)
    (y : E) (a : ℕ) (ha : a ≤ 2) (i : E) :
    (moment D f g ((X - C y.val)^a * basic E i) L).eval z = 0 := by
  let U := (X - C y.val)^a * basic E i
  have he : 0 < E.card := Finset.card_pos.mpr ⟨i.val, i.property⟩
  have hu : U.natDegree ≤ a + (E.card - 1) := by
    apply natDegree_mul_le.trans
    rw [natDegree_pow, natDegree_X_sub_C, mul_one, basic_degree]
  have hd : (U * L * p).natDegree < D.card - 1 := by
    have h1 := natDegree_mul_le (p := U) (q := L)
    have h2 := natDegree_mul_le (p := U * L) (q := p)
    omega
  rw [eval_moment, ← wt_sum D (U * L * p) hd]
  apply Finset.sum_congr rfl
  intro x hx
  have h := herr x hx
  rw [mul_sub, sub_eq_zero] at h
  rw [mul_assoc _ (L.eval x), h]
  simp only [U, eval_mul, mul_assoc]

end MCA
end ShiftMomentsProof

section ShiftCoreProof
namespace MCA
open Polynomial
variable {F : Type*} [Field F] [DecidableEq F]

theorem transfer {D E Z : Finset F} {f g : F → F}
    {P : F → F[X]} {v : E → F[X]} {d : F[X]} {k : ℕ}
    (hn : 2*E.card+k+2 ≤ D.card)
    (hZ : E.card + 1 < Z.card)
    (hp : ∀ z ∈ Z, (P z).natDegree < k)
    (herr : ∀ z ∈ Z, ∀ x ∈ D,
      (loc E v d z).eval x * (f x + z*g x - (P z).eval x) = 0)
    (hv : ∀ j, (v j).natDegree ≤ E.card) (hd : d.natDegree ≤ E.card)
    (y : E) (a : ℕ) (ha : a ≤ 2) (i : E) :
    (∑ j, shifted D E f g y a i (basic E j) * v j) +
       shifted D E f g y a i (Lagrange.nodal E id) * d = 0 := by
  unfold shifted
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Z
  · intro z hz
    have he := shift_zero hn (hp z hz) (degree_loc E v d z) (herr z hz) y a ha i
    refine Eq.trans ?_ he
    simp only [eval_add, eval_finsetSum, eval_mul, eval_moment,loc,eval_C]
    have dist (b c e t : F) : b * (c+e) * t = b*c*t + b*e*t := by ring
    conv_rhs => simp only [Finset.sum_mul, Finset.mul_sum, dist, Finset.sum_add_distrib]
    conv_lhs => simp only [Finset.sum_mul]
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
  · apply lt_of_le_of_lt _ hZ
    apply natDegree_add_le_of_degree_le
    · apply natDegree_sum_le_of_forall_le
      intro j _
      exact natDegree_mul_le.trans ((Nat.add_le_add (moment_degree _ _ _ _ _) (hv j)).trans
        (by omega))
    · exact natDegree_mul_le.trans ((Nat.add_le_add (moment_degree _ _ _ _ _) hd).trans
        (by omega))

omit [DecidableEq F] in
theorem iterate3 (d v t : F[X]) (G : ℕ → F[X]) (hd : d ≠ 0) (hg : G 0 = d)
    (he : ∀ a : ℕ, a ≤ 2 → d * G (a+1) = v*t*G a) :
    d^2 * G 3 = v^3*t^3 := by
  have h1 : G 1 = v*t := by
    apply mul_left_cancel₀ hd
    rw [he 0 (by decide),hg,mul_comm]
  have h2 : d * G 2 = v*t*(v*t) := by rw [he 1 (by decide),h1]
  calc
    _ = d * (d * G 3) := by ring
    _ = d * (v*t*G 2) := by rw [he 2 (by decide)]
    _ = v*t*(d*G 2) := by ring
    _ = _ := by rw [h2]; ring

omit [DecidableEq F] in
theorem cubic_form (d v : F[X]) (c : F) (G : ℕ → F[X]) (m : ℕ) (hd : d ≠ 0)
    (hc : c ≠ 0) (hg : G 0 = d) (hm : (G 3).natDegree ≤ m)
    (he : ∀ a : ℕ, a ≤ 2 → d * G (a+1) = v*C c*G a) :
    ∃ w : F[X], w.natDegree ≤ m ∧ v^3 = d^2*w := by
  refine ⟨C ((c^3)⁻¹) * G 3, (natDegree_C_mul_le _ _).trans hm,?_⟩
  have h := iterate3 d v (C c) G hd hg he
  calc
    _ = C ((c^3)⁻¹) * (v^3*C c^3) := by
      rw [← map_pow, mul_comm (v^3), ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ (pow_ne_zero 3 hc), map_one, one_mul]
    _ = _ := by rw [← h]; ring

end MCA
end ShiftCoreProof

section PrimitiveProof
/-!
# A common factor from cubic divisibility

For each numerator v, the denominator squared divides v cubed. The
same divisibility persists when replacing two numerators by their gcd.
Removing the resulting common factor bounds all remaining degrees.
-/

namespace MCA

open Polynomial

variable {F I : Type*} [Field F]

/-- If p divides two Nth powers, it divides the Nth power of their gcd.
Use Bézout on the coprime pair left after removing the gcd. -/
private theorem power_gcd_step {a b p : F[X]} {N : ℕ} (ha : a ≠ 0)
    (hpa : p ∣ a ^ N) (hpb : p ∣ b ^ N) :
    ∃ g : F[X], g ∣ a ∧ g ∣ b ∧ p ∣ g ^ N := by
  classical
  let g := EuclideanDomain.gcd a b
  have hga : g ∣ a := EuclideanDomain.gcd_dvd_left a b
  have hgb : g ∣ b := EuclideanDomain.gcd_dvd_right a b
  have hg : g ≠ 0 := ne_zero_of_dvd_ne_zero ha hga
  refine ⟨g, hga, hgb, ?_⟩
  obtain ⟨x, hx⟩ := hga
  obtain ⟨y, hy⟩ := hgb
  have hxy : IsCoprime x y := by
    refine ⟨EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b, ?_⟩
    apply mul_left_cancel₀ hg
    calc
      _ = (g*x) * EuclideanDomain.gcdA a b + (g*y) * EuclideanDomain.gcdB a b := by ring
      _ = g := by rw [← hx, ← hy]; exact (EuclideanDomain.gcd_eq_gcd_ab a b).symm
      _ = _ := (mul_one _).symm
  obtain ⟨u, v, huv⟩ := hxy.pow (m := N) (n := N)
  have heq : g ^ N = u * a ^ N + v * b ^ N := by
    calc
      _ = (u * x ^ N + v * y ^ N) * g ^ N := by rw [huv, one_mul]
      _ = u * (g*x) ^ N + v * (g*y) ^ N := by rw [mul_pow, mul_pow]; ring
      _ = _ := by rw [← hx, ← hy]
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_right hpa _) (dvd_mul_of_dvd_right hpb _)

/-- Iterate the gcd step over any finite set, starting at d. -/
private theorem common_power_factor {d p : F[X]} {N : ℕ}
    (hd : d ≠ 0) (hpd : p ∣ d ^ N) (v : I → F[X]) (hv : ∀ i, p ∣ v i ^ N)
    (s : Finset I) : ∃ h : F[X], h ∣ d ∧ (∀ i ∈ s, h ∣ v i) ∧ p ∣ h ^ N := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨d, dvd_refl _, by simp, hpd⟩
  | @insert i s _ ih =>
    obtain ⟨a, had, hav, hpa⟩ := ih
    obtain ⟨g, hga, hgi, hpg⟩ := power_gcd_step (ne_zero_of_dvd_ne_zero hd had) hpa (hv i)
    refine ⟨g, hga.trans had, ?_, hpg⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact hgi
    · exact hga.trans (hav j hjs)

/-- A cubic identity with a common squared denominator and uniformly
bounded coefficients simultaneously reduces the degrees by a factor of three. -/
theorem normalize_cube [Fintype I] (d : F[X]) (v : I → F[X]) (m : ℕ)
    (hd : d ≠ 0) (hdm : d.natDegree ≤ m)
    (hc : ∀ i, ∃ w : F[X], w.natDegree ≤ m ∧ v i ^ 3 = d ^ 2 * w) :
    ∃ (h c : F[X]) (u : I → F[X]), h ≠ 0 ∧ d = h*c ∧ (∀ i, v i = h*u i) ∧
      3*c.natDegree ≤ m ∧ ∀ i, 3*(u i).natDegree ≤ m := by
  have hp (i : I) : d ^ 2 ∣ v i ^ 3 := by
    obtain ⟨w, _, hw⟩ := hc i
    exact ⟨w, hw⟩
  obtain ⟨h, hhd, hhv, hph⟩ := common_power_factor hd
    (pow_dvd_pow d (by decide : 2 ≤ 3)) v hp Finset.univ
  have hh := ne_zero_of_dvd_ne_zero hd hhd
  obtain ⟨c, hdc⟩ := hhd
  have hu (i : I) : ∃ u, v i = h*u := hhv i (Finset.mem_univ i)
  choose u hu using hu
  refine ⟨h, c, u, hh, hdc, hu, ?_, ?_⟩
  · have hc' : c ≠ 0 := right_ne_zero_of_mul (hdc ▸ hd)
    have hcdeg := natDegree_le_of_dvd hph (pow_ne_zero 3 hh)
    rw [natDegree_pow, natDegree_pow] at hcdeg
    have he := congrArg natDegree hdc
    rw [natDegree_mul hh hc'] at he
    omega
  · intro i
    by_cases hi : u i = 0
    · simp [hi]
    obtain ⟨w, hw, he⟩ := hc i
    rw [hu i, mul_pow] at he
    have hw' : w ≠ 0 := right_ne_zero_of_mul (he ▸
      mul_ne_zero (pow_ne_zero 3 hh) (pow_ne_zero 3 hi))
    have hdeg := congrArg natDegree he
    rw [natDegree_mul (pow_ne_zero 3 hh) (pow_ne_zero 3 hi),
      natDegree_mul (pow_ne_zero 2 hd) hw', natDegree_pow, natDegree_pow, natDegree_pow] at hdeg
    have hbound := natDegree_le_of_dvd hph (pow_ne_zero 3 hh)
    rw [natDegree_pow, natDegree_pow] at hbound
    omega

end MCA
end PrimitiveProof

section CubicLocatorProof
namespace MCA
open Polynomial
variable {F : Type*} [Field F] [DecidableEq F]

theorem shift_cube {D E Z : Finset F} {f g : F → F}
    {P : F → F[X]} {v : E → F[X]} {k : ℕ}
    (hn : 2*E.card+k+2 ≤ D.card) (hZ : E.card+1 < Z.card)
    (hp : ∀ z ∈ Z, (P z).natDegree < k)
    (herr : ∀ z ∈ Z, ∀ x ∈ D,
      (loc E v (gram D E f g).det z).eval x * (f x + z*g x - (P z).eval x) = 0)
    (hv : ∀ j, (v j).natDegree ≤ E.card)
    (hd : (gram D E f g).det.natDegree ≤ E.card)
    (hd0 : (gram D E f g).det ≠ 0) (y : E) :
    ∃ w : F[X], w.natDegree ≤ E.card ∧ v y^3 = (gram D E f g).det^2 * w := by
  let M (a : ℕ) : Matrix E E F[X] :=
    Matrix.of (fun i j => shifted D E f g y a i (basic E j))
  let b (a : ℕ) (i : E) := shifted D E f g y a i (Lagrange.nodal E id)
  let c := -(wt E y.val) * ∏ j ∈ Finset.univ.erase y, (j.val - y.val)
  have hc : c ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.mpr (wt_ne y.property)) (Finset.prod_ne_zero_iff.mpr ?_)
    intro j hj
    exact sub_ne_zero.mpr fun hh => (Finset.mem_erase.mp hj).1 (Subtype.ext hh)
  have h0 : M 0 = gram D E f g := by
    ext i j
    simp [M,shifted,gram]
  have hdeg := cofactorDetDegree (M 3) (fun _ _ => moment_degree _ _ _ _ _)
  rw [Fintype.card_coe] at hdeg
  refine cubic_form _ _ c (fun a => (M a).det) _ hd0 hc (by rw [h0]) hdeg ?_
  intro a ha
  have hh := shift_det_ring (M a) (M (a+1)) (b a) v
    (fun j => C (wt E j.val)) (fun j => C (j.val-y.val))
    (gram D E f g).det y (by simp) (shift_recur D E f g y a)
    (transfer hn hZ hp herr hv hd y a ha)
  rw [hh]
  unfold c
  rw [map_mul,map_neg,map_prod]
  ring

theorem thin_locator {D E Z : Finset F} {f g : F → F} {P : F → F[X]} {k : ℕ} {z₀ : F}
    (hn : 2*E.card+k+2 ≤ D.card) (hZ : E.card+1 < Z.card) (hz : z₀ ∈ Z)
    (hp : ∀ z ∈ Z, (P z).natDegree < k)
    (hE : E = errors D f g (P z₀) z₀)
    (hmax : ∀ z ∈ Z, (errors D f g (P z) z).card ≤ E.card) :
    ∃ (u : E → F[X]) (c : F[X]), c.eval z₀ ≠ 0 ∧
      (∀ x, (locAt E u c x).natDegree ≤ E.card/3) ∧
      (∀ i : E, (∑ j, moment D f g (basic E i) (basic E j) * u j) +
        moment D f g (basic E i) (Lagrange.nodal E id) * c = 0) := by
  let G := gram D E f g
  let b := fun i : E => moment D f g (basic E i) (Lagrange.nodal E id)
  let v := G.cramer (-b)
  have hD : 2*E.card+k ≤ D.card := by omega
  have hd0 : G.det.eval z₀ ≠ 0 := gram_ne hD (hp z₀ hz) hE le_rfl
  have hd : G.det ≠ 0 := fun h => hd0 (by rw [h,eval_zero])
  have hdg : G.det.natDegree ≤ E.card := by
    simpa using cofactorDetDegree G (fun _ _ => moment_degree _ _ _ _ _)
  have hv (j : E) : (v j).natDegree ≤ E.card := by
    dsimp only [v]
    rw [Matrix.cramer_apply, ← Fintype.card_coe E]
    apply cofactorDetDegree
    intro i l
    by_cases he : l = j
    · subst l
      rw [Matrix.updateCol_self, Pi.neg_apply, natDegree_neg]
      exact moment_degree _ _ _ _ _
    · rw [Matrix.updateCol_ne he]
      exact moment_degree _ _ _ _ _
  have heq (i : E) : (∑ j, G i j * v j) + b i * G.det = 0 := by
    have h := congrFun (Matrix.mulVec_cramer G (-b)) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, mul_neg] at h
    dsimp only [v]
    rw [h,mul_comm (b i),neg_add_cancel]
  have herr : ∀ z ∈ Z, ∀ x ∈ D, (loc E v G.det z).eval x *
      (f x + z*g x - (P z).eval x) = 0 := by
    intro z hz'
    exact root_force hD (hp z hz') le_rfl (degree_loc E v G.det z) (hmax z hz')
      (fun i => loc_equation D E f g v G.det (basic E i) (heq i) z)
  obtain ⟨h,c,u,hh,hdc,hu,hc,hud⟩ := normalize_cube G.det v E.card hd hdg
    (shift_cube hn hZ hp herr hv hdg hd)
  refine ⟨u,c,?_,?_,?_⟩
  · rw [hdc,eval_mul] at hd0
    exact right_ne_zero_of_mul hd0
  · intro x
    apply natDegree_add_le_of_degree_le
    · apply natDegree_sum_le_of_forall_le
      intro i _
      have := hud i
      exact (natDegree_mul_C_le _ _).trans (by omega)
    · exact (natDegree_mul_C_le _ _).trans (by omega)
  · intro i
    change (∑ j, G i j * u j) + b i * c = 0
    apply mul_left_cancel₀ hh
    rw [mul_zero, mul_add, Finset.mul_sum]
    have e := heq i
    simp only [hu,hdc] at e
    simpa only [mul_left_comm] using e

end MCA
end CubicLocatorProof

section SmallLowerProof
/-!
# One exceptional slope per selected position

Choose r+1 points and put (-x,1) at each selected point x. The
linear combination with slope x cancels there, but the direction
cannot fit that point together with all the unselected positions.
-/

namespace MCA
open Polynomial

theorem small_lower {F : Type*} [Field F] (k r : ℕ) (D : Finset F)
    (hk : 0 < k) (hs : r+1+k ≤ D.card) :
    ∃ (f g : F → F) (Z : Finset F), Z.card = r+1 ∧ ∀ z ∈ Z, Bad k r D f g z := by
  classical
  obtain ⟨U, hUD, hU⟩ := Finset.exists_subset_card_eq (show r+1 ≤ D.card by omega)
  let f : F → F := fun x => if x ∈ U then -x else 0
  let g : F → F := fun x => if x ∈ U then 1 else 0
  have hrest : (D \ U).card = D.card - (r+1) := by
    rw [Finset.card_sdiff_of_subset hUD, hU]
  refine ⟨f, g, U, hU, ?_⟩
  intro z hz
  have hout : z ∉ D \ U := fun h => (Finset.mem_sdiff.mp h).2 hz
  refine ⟨insert z (D \ U), Finset.insert_subset (hUD hz) Finset.sdiff_subset,
    ?_, ⟨0, by simpa using hk, ?_⟩, ?_⟩
  · rw [Finset.card_insert_of_notMem hout]
    omega
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · simp [f, g, hz]
    · simp [f, g, (Finset.mem_sdiff.mp h).2]
  · rintro ⟨_, p, hp, he⟩
    have heq : p = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p (D \ U)
      · intro x hx
        rw [← he x (Finset.mem_insert_of_mem hx)]
        exact ite_eq_right (Finset.mem_sdiff.mp hx).2
      · omega
    have h := he z (Finset.mem_insert_self _ _)
    simp [heq, g, hz] at h

end MCA
end SmallLowerProof

section SubEndpointProof
namespace MCA
open Polynomial
variable {F : Type*} [Field F]

/-- With two spare moments the maximal number below the endpoint is r+1.
The whole argument works with a finite set of slopes in any field. -/
theorem below_upper {k r : ℕ} {D Z : Finset F} {f g : F → F}
    (ht : 2*k+r ≤ D.card+1) (hn : 2*r+k+2 ≤ D.card)
    (hb : ∀ z ∈ Z, Bad k r D f g z) : Z.card ≤ r+1 := by
  classical
  by_contra hmany
  have hZ : Z.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨P,hp⟩ := choose_fits hb
  obtain ⟨z₀,hz₀,hmax⟩ := Z.exists_max_image
    (fun z => (errors D f g (P z) z).card) hZ
  let E := errors D f g (P z₀) z₀
  have hE : E.card ≤ r := (hp z₀ hz₀).2
  have hED : E ⊆ D := Finset.filter_subset _ _
  have hP (z : F) (hz : z ∈ Z) := (hp z hz).1
  have hD : 2*r+k ≤ D.card := by omega
  apply hmany
  by_cases he : E.card = 0
  · apply tail_bound hD hb hED hE P hP
    intro z hz x hx _
    by_contra h
    have hm : (errors D f g (P z) z).card ≤ E.card := hmax z hz
    have := Finset.card_pos.mpr
      (show (errors D f g (P z) z).Nonempty from ⟨x, Finset.mem_filter.mpr ⟨hx,h⟩⟩)
    omega
  obtain ⟨u,c,hc,ha,heq⟩ := thin_locator (D := D) (E := E) (f := f) (g := g)
    (by omega) (by omega) hz₀ hP rfl hmax
  let L := loc E u c
  let A := locAt E u c
  have hL (z : F) : (L z).natDegree ≤ E.card := degree_loc E u c z
  have hA (x : F) (_ : x ∈ D) : (A x).natDegree ≤ E.card/3 := ha x
  have hal (x : F) (_ : x ∈ D) (z : F) : (A x).eval z = (L z).eval x :=
    eval_locAt E u c x z
  have herr (z : F) (hz : z ∈ Z) : ∀ x ∈ D,
      (L z).eval x * (f x + z*g x - (P z).eval x) = 0 :=
    root_force hD (hP z hz) hE (hL z) (hmax z hz)
      (fun i => loc_equation D E f g u c (basic E i) (heq i) z)
  have hs (x : F) (hx : x ∈ E) : f x + z₀*g x ≠ (P z₀).eval x :=
    (Finset.mem_filter.mp hx).2
  have hsimple (y : F) (hy : y ∈ E) : (L z₀).derivative.eval y ≠ 0 := by
    apply Chart.simple _ E (loc_ne_zero E u c z₀ hc) (hL z₀) _ y hy
    intro x hx
    exact (mul_eq_zero.mp (herr z₀ hz₀ x (hED hx))).resolve_right (sub_ne_zero.mpr (hs x hx))
  have hdeg (z : F) (hz : z ∈ Z) :
      (L z).natDegree + 2*(P z).natDegree < D.card := by
    have := hL z
    have := hP z hz
    omega
  have hzA (y : F) (hy : y ∈ E) : A y = 0 := by
    obtain ⟨B,hB,hBy⟩ := Chart.detector_general D Z (E.card/3)
      L A P f g hA hal hdeg herr y
    exact Chart.force (A y) B Z (E.card/3) (ha y) hB (by omega)
      L P (fun z => f y + z*g y) y (fun z _ => hal y (hED hy) z) hBy
      (fun z hz => herr z hz y (hED hy)) z₀ hz₀ (hsimple y hy) (hs y hy)
  -- The normalized coefficients vanish identically on the original support.
  have hu (i : E) : u i = 0 := by
    have heval : A i.val = u i := by
      have hnodal : (Lagrange.nodal E id).eval i.val = 0 := by
        rw [Lagrange.nodal_eq_mul_nodal_erase i.property]
        simp
      dsimp only [A,locAt]
      rw [hnodal,map_zero,mul_zero,add_zero,Finset.sum_eq_single i]
      · rw [show (basic E i).eval i.val = 1 from
          Lagrange.eval_basis_self (v := id) (Set.injOn_id _) i.property,map_one,mul_one]
      · intro j _ hji
        rw [show (basic E j).eval i.val = 0 from
          Lagrange.eval_basis_of_ne (v := id) (fun h => hji (Subtype.ext h)) i.property,
          map_zero,mul_zero]
      · simp
    exact heval.symm.trans (hzA i.val i.property)
  -- Cancel in the polynomial ring before specialization, so no slope is discarded.
  have hnz : c ≠ 0 := fun h => hc (by rw [h,eval_zero])
  have hq (i : E) : moment D f g (basic E i) (Lagrange.nodal E id) = 0 := by
    have h := heq i
    simp only [hu,mul_zero,Finset.sum_const_zero,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right hnz
  apply tail_bound hD hb hED hE P hP
  intro z hz x hx hxE
  have hr := root_force hD (hP z hz) hE
    (L := Lagrange.nodal E id) (by rw [Lagrange.natDegree_nodal])
    (hmax z hz) (fun i => by rw [hq i,eval_zero]) x hx
  have hval : (Lagrange.nodal E id).eval x ≠ 0 := by
    simp [Lagrange.nodal,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero,hxE]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left hval)

theorem below_count [Fintype F] (k r : ℕ) (D : Finset F) (hk : 0 < k)
    (ht : 2*k+r ≤ D.card+1) (hn : 2*r+k+2 ≤ D.card) :
    IsGreatest {c : ℕ | ∃ f g : F → F, c = Nat.card {z : F // Bad k r D f g z}} (r+1) := by
  classical
  let S := fun f g : F → F => Finset.univ.filter (Bad k r D f g)
  have he (f g : F → F) : Nat.card {z : F // Bad k r D f g z} = (S f g).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hu (f g : F → F) : (S f g).card ≤ r+1 :=
    below_upper (f := f) (g := g) ht hn fun _ hz => (Finset.mem_filter.mp hz).2
  constructor
  · obtain ⟨f,g,Z,hc,hb⟩ := small_lower k r D hk (by omega)
    refine ⟨f,g,?_⟩
    rw [he]
    apply le_antisymm _ (hu f g)
    rw [← hc]
    exact Finset.card_le_card (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z,hb z hz⟩)
  · rintro _ ⟨f,g,rfl⟩
    rw [he]
    exact hu f g

end MCA
end SubEndpointProof

section CurveProof
namespace MCA
variable {F : Type*} [Field F] [Fintype F]

/-- The complete count through the last unique-decoding radius. -/
theorem count_curve (k r : ℕ) (D : Finset F) (hk : 2 ≤ k) (hl : k ≤ r+1)
    (hn : D.card = 2*r+k) (s : ℕ) (hs : s ≤ r) :
    IsGreatest {c : ℕ | ∃ f g : F → F, c = Nat.card {z : F // Bad k s D f g z}}
      (if s < r then s+1 else 2*r+2) := by
  split
  · exact below_count k s D (by omega) (by omega) (by omega)
  · have := show s = r by omega
    subst s
    exact finite_count k r D ⟨hk,hl⟩ hn

theorem quarter_curve (t : ℕ) (D : Finset F) (ht : 0 < t) (hn : D.card = 8*t)
    (s : ℕ) (hs : s ≤ 3*t) :
    IsGreatest {c : ℕ | ∃ f g : F → F, c = Nat.card {z : F // Bad (2*t) s D f g z}}
      (if s < 3*t then s+1 else 6*t+2) := by
  have h := count_curve (2*t) (3*t) D (by omega) (by omega) (by omega) s hs
  rwa [show 2*(3*t)+2 = 6*t+2 by omega] at h

/-- A bound on the field size that covers all budgets below the endpoint
count, as well as the first two budgets at or above it for k ≥ 4. -/
theorem sweep (k r : ℕ) (D : Finset F) (hk : 2 ≤ k) (hl : k ≤ r+1)
    (hn : D.card = 2*r+k)
    (hb : Fintype.card F / 2^128 < 2*r+2 ∨
      (4 ≤ k ∧ Fintype.card F / 2^128 < 2*r+4)) (s : ℕ) :
    BelowTarget k s D ↔
      (s < r ∧ s < Fintype.card F / 2^128) ∨
      (s = r ∧ 2*r+2 ≤ Fintype.card F / 2^128) := by
  by_cases ht : 2*r+2 ≤ Fintype.card F / 2^128
  · rw [threshold128 k r D (by omega) hl hn ht (by omega)]
    omega
  rw [target_iff]
  constructor
  · intro hw
    have hs : s < r := by
      by_contra he
      obtain ⟨f,g,Z,hc,hbad⟩ := lower k r D (by omega) (by omega) (by omega)
      have := hw f g Z (fun z hz => (hbad z hz).mono (by omega))
      omega
    obtain ⟨f,g,Z,hc,hbad⟩ := small_lower k s D (by omega) (by omega)
    have := hw f g Z hbad
    omega
  · intro hs f g Z hbad
    have := below_upper (by omega) (by omega) hbad
    omega

end MCA
end CurveProof

#print axioms MCA.shift_det_ring
#print axioms MCA.shift_zero
#print axioms MCA.normalize_cube
#print axioms MCA.thin_locator
#print axioms MCA.below_upper
#print axioms MCA.small_lower
#print axioms MCA.below_count
#print axioms MCA.count_curve
#print axioms MCA.quarter_curve
#print axioms MCA.sweep
