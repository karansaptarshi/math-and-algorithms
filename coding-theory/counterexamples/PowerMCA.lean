import ExactInterval

/-!
# A polynomial detector of arbitrary order

Use T as the outer polynomial variable and X for the inner one. The
division by the fixed nodal polynomial (in X) is a linear operation,
so it does not increase the degree in the challenge T.
-/
namespace MCA.Power
open Polynomial
variable {F : Type*} [Field F]

noncomputable def interp [DecidableEq F] (D : Finset F) (W : F → F[X]) : F[X][X] :=
  ∑ x ∈ D, (W x).map C * C (Lagrange.basis D id x)

theorem interp_deg [DecidableEq F] (D : Finset F) (W : F → F[X]) {d : ℕ}
    (h : ∀ x ∈ D, (W x).natDegree ≤ d) : (interp D W).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro x hx
  exact (natDegree_mul_C_le _ _).trans (natDegree_map_le.trans (h x hx))

theorem interp_eval [DecidableEq F] (D : Finset F) (W : F → F[X]) (z : F) :
    (interp D W).eval (C z) = Lagrange.interpolate D id (fun x => (W x).eval z) := by
  simp only [interp,eval_finsetSum,eval_mul,eval_map_apply,eval_C,Lagrange.interpolate_apply]

theorem extract (H : F[X][X]) (q : F[X]) (y : F) :
    ∃ B : F[X], B.natDegree ≤ H.natDegree ∧
      ∀ z : F, B.eval z = ((H.eval (C z)) /ₘ q).eval y := by
  let w := fun i => ((H.coeff i /ₘ q).eval y)
  refine ⟨∑ i ∈ Finset.range (H.natDegree+1), C (w i) * X^i,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  · intro z
    rw [eval_eq_sum_range (C z)]
    change _ = ((divByMonicHom q) _).eval y
    rw [map_sum,eval_finsetSum,eval_finsetSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_mul,eval_C,eval_pow,eval_X,mul_comm (H.coeff i),← map_pow,C_mul',map_smul,
      ← C_mul',eval_mul,eval_C,mul_comm]
    rfl

/-- The recursion avoids all denominators in the challenge variable. -/
noncomputable def expression (L N A : F[X][X]) : ℕ → F[X][X]
  | 0 => A
  | d+1 => N * expression L N A d + (N - L*A)^(d+1) * A

theorem expression_eval (L N A : F[X][X]) (z : F) (P : F[X])
    (hn : N.eval (C z) = L.eval (C z) * P) (d : ℕ) :
    (expression L N A d).eval (C z) =
      L.eval (C z)^d * (P^(d+1) - (P-A.eval (C z))^(d+1)) := by
  induction d with
  | zero => simp [expression]
  | succ d ih =>
    rw [expression,eval_add,eval_mul,eval_mul,eval_pow,eval_sub,eval_mul,ih,hn,
      ← mul_sub,mul_pow]
    simp only [pow_succ]
    ring

theorem expression_deg (L N A : F[X][X]) (v : ℕ)
    (hl : L.natDegree ≤ v) (hn : N.natDegree ≤ v+1)
    (ha : A.natDegree ≤ 1) (d : ℕ) :
    (expression L N A d).natDegree ≤ d*(v+1)+1 := by
  induction d with
  | zero => simpa [expression] using ha
  | succ d ih =>
    rw [expression]
    apply natDegree_add_le_of_degree_le
    · apply natDegree_mul_le.trans
      apply (Nat.add_le_add hn ih).trans
      rw [Nat.succ_mul]
      omega
    · apply natDegree_mul_le.trans
      apply Nat.add_le_add _ ha
      apply natDegree_pow_le.trans
      apply Nat.mul_le_mul_left
      exact (natDegree_sub_le _ _).trans (max_le hn (natDegree_mul_le.trans (Nat.add_le_add hl ha)))

end MCA.Power

namespace MCA.Power
open Polynomial

variable {F : Type*} [Field F]

theorem nodal_factor (D : Finset F) (A L P : F[X])
    (h : ∀ x ∈ D, L.eval x * (P.eval x - A.eval x) = 0) :
    ∃ U : F[X], L * (P-A) = Lagrange.nodal D id * U := by
  let W := Lagrange.nodal D id
  have hW : W.Monic := Lagrange.nodal_monic
  have hdeg : W.natDegree = D.card := Lagrange.natDegree_nodal
  change W ∣ L * (P-A)
  apply (modByMonic_eq_zero_iff_dvd hW).mp
  by_contra he
  have hlt := degree_modByMonic_lt (L * (P-A)) hW
  rw [degree_eq_natDegree hW.ne_zero, hdeg] at hlt
  apply he
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ D _ ((natDegree_lt_iff_degree_lt he).mpr hlt)
  intro x hx
  have hn : W.eval x = 0 := Lagrange.eval_nodal_at_node (v := id) hx
  have hh := congrArg (fun p : F[X] => p.eval x) (modByMonic_add_div (L*(P-A)) W)
  simp only [eval_add,eval_mul,eval_sub,hn,zero_mul,add_zero,h x hx] at hh
  exact hh

theorem divide_detector (D : Finset F) (A L P U : F[X]) (d : ℕ)
    (hdeg : d * L.natDegree + (d+1) * P.natDegree < d * D.card)
    (hu : L * (P-A) = Lagrange.nodal D id * U) :
    (L^d * (P^(d+1) - (P-A)^(d+1))) /ₘ (Lagrange.nodal D id)^d =
      0 - U^d * (P-A) := by
  have hW : ((Lagrange.nodal D id)^d).Monic := Lagrange.nodal_monic.pow d
  have h0 : (L^d * P^(d+1)) /ₘ (Lagrange.nodal D id)^d = 0 := by
    apply (divByMonic_eq_zero_iff hW).mpr
    rw [degree_eq_natDegree hW.ne_zero,natDegree_pow,Lagrange.natDegree_nodal]
    apply small_degree
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rwa [natDegree_pow,natDegree_pow]
  rw [mul_sub,sub_divByMonic,h0,pow_succ (P-A),← mul_assoc,← mul_pow,hu,mul_pow,
      mul_assoc, mul_divByMonic_cancel_left _ hW]

theorem local_detection (D : Finset F) (A L P U : F[X]) (d : ℕ) (y : F) (hy : y ∈ D)
    (hdeg : d * L.natDegree + (d+1)*P.natDegree < d*D.card)
    (hu : L*(P-A) = Lagrange.nodal D id * U) :
    let B := ((L^d * (P^(d+1) - (P-A)^(d+1))) /ₘ (Lagrange.nodal D id)^d).eval y
    L.eval y * B = 0 ∧
      (L.derivative.eval y ≠ 0 → P.eval y ≠ A.eval y → B ≠ 0) := by
  dsimp only
  rw [divide_detector D A L P U d hdeg hu,eval_sub,eval_zero,eval_mul,eval_pow,eval_sub]
  have hW : (Lagrange.nodal D id).eval y = 0 := Lagrange.eval_nodal_at_node (v := id) hy
  have h := congrArg (fun p : F[X] => p.eval y) hu
  simp only [eval_mul,eval_sub,hW,zero_mul] at h
  constructor
  · rcases mul_eq_zero.mp h with h | h <;> simp [h]
  · intro hl hp
    have he := sub_ne_zero.mpr hp
    have h0 := (mul_eq_zero.mp h).resolve_right he
    have hU : U.eval y ≠ 0 := by
      intro hny
      have hh := congrArg (fun p : F[X] => p.derivative.eval y) hu
      simp only [derivative_mul,eval_add,eval_mul,eval_sub,h0,hW,hny,zero_mul,mul_zero,
        add_zero] at hh
      exact mul_ne_zero hl he hh
    rw [zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero d hU) he)

variable [DecidableEq F]

theorem force_position {D E Z : Finset F} {f g : F → F} {L A P : F → F[X]}
    {v d : ℕ} {z₀ : F}
    (hsmall : ∀ z ∈ Z, (L z).natDegree + (P z).natDegree < D.card)
    (hdeg : ∀ z ∈ Z, d*(L z).natDegree + (d+1)*(P z).natDegree < d*D.card)
    (ha : ∀ x ∈ D, (A x).natDegree ≤ v)
    (hal : ∀ x ∈ D, ∀ z, (A x).eval z = (L z).eval x)
    (herr : ∀ z ∈ Z, ∀ x ∈ D, (L z).eval x * (f x + z*g x - (P z).eval x) = 0)
    (hZ : (d+1)*(v+1) < Z.card) (hz₀ : z₀ ∈ Z) (hnz : L z₀ ≠ 0)
    (hED : E ⊆ D) (hm : (L z₀).natDegree ≤ E.card)
    (hmis : ∀ y ∈ E, f y + z₀*g y ≠ (P z₀).eval y)
    (y : F) (hy : y ∈ E) : A y = 0 := by
  let w := fun x => C (f x) + X * C (g x)
  have hw (x : F) : (w x).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · simp
    · exact (natDegree_mul_C_le _ _).trans (by simp)
  let W := interp D w
  let B := interp D A
  let N := interp D (fun x => A x * w x)
  have hW (z x : F) (hx : x ∈ D) : (W.eval (C z)).eval x = f x + z*g x := by
    unfold W
    rw [interp_eval]
    have h := Lagrange.eval_interpolate_at_node (fun u => (w u).eval z) (Set.injOn_id _) hx
    simpa only [w,id_eq,eval_add,eval_mul,eval_C,eval_X] using h
  have hB (z : F) (hz : z ∈ Z) : B.eval (C z) = L z := by
    unfold B
    rw [interp_eval]
    exact (Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _)
      (small_degree (by have := hsmall z hz; omega)) (fun x hx => (hal x hx z).symm)).symm
  have hN (z : F) (hz : z ∈ Z) : N.eval (C z) = L z * P z := by
    unfold N
    rw [interp_eval]
    symm
    apply Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _)
      (small_degree (lt_of_le_of_lt natDegree_mul_le (hsmall z hz)))
    intro x hx
    simp only [eval_mul,id_eq,hal x hx z,w,eval_add,eval_C,eval_X]
    exact (sub_eq_zero.mp (by rw [← mul_sub]; exact herr z hz x hx)).symm
  have hn : N.natDegree ≤ v+1 :=
    interp_deg _ _ (fun x hx => natDegree_mul_le.trans (Nat.add_le_add (ha x hx) (hw x)))
  have hh := expression_deg B N W v (interp_deg D A ha) hn (interp_deg D w fun x _ => hw x) d
  obtain ⟨R,hR,hRe⟩ := extract (expression B N W d) ((Lagrange.nodal D id)^d) y
  have hloc (z : F) (hz : z ∈ Z) :
      (A y).eval z * R.eval z = 0 ∧
      ((L z).derivative.eval y ≠ 0 → f y + z*g y ≠ (P z).eval y → R.eval z ≠ 0) := by
    obtain ⟨U,hU⟩ := nodal_factor D (W.eval (C z)) (L z) (P z) (by
      intro x hx
      rw [hW z x hx,← neg_sub, mul_neg,herr z hz x hx, neg_zero])
    rw [hal y (hED hy) z,hRe z,expression_eval B N W z (P z) (by rw [hB z hz,hN z hz]),hB z hz]
    have h := local_detection D _ _ _ U d y (hED hy) (hdeg z hz) hU
    exact ⟨h.1,fun hs he => h.2 hs (by rw [hW z y (hED hy)];exact Ne.symm he)⟩
  have hs : (L z₀).derivative.eval y ≠ 0 := by
    apply Chart.simple _ E hnz hm _ y hy
    intro x hx
    exact (mul_eq_zero.mp (herr z₀ hz₀ x (hED hx))).resolve_right (sub_ne_zero.mpr (hmis x hx))
  have hr := (hloc z₀ hz₀).2 hs (hmis y hy)
  have hprod : A y * R = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Z
    · intro z hz
      rw [eval_mul]
      exact (hloc z hz).1
    · apply lt_of_le_of_lt natDegree_mul_le
      have := ha y (hED hy)
      rw [Nat.succ_mul] at hZ
      omega
  exact (mul_eq_zero.mp hprod).resolve_right (fun h => hr (by rw [h,eval_zero]))

end MCA.Power

namespace MCA.Higher
open Polynomial
variable {F : Type*} [Field F] [DecidableEq F]

theorem shift_zero {D E : Finset F} {f g : F → F} {k t : ℕ} {z : F} {L p : F[X]}
    (hn : 2*E.card+k+t ≤ D.card) (hp : p.natDegree < k) (hL : L.natDegree ≤ E.card)
    (herr : ∀ x ∈ D, L.eval x * (f x + z*g x - p.eval x) = 0)
    (y : E) (a : ℕ) (ha : a ≤ t) (i : E) :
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

theorem transfer {D E Z : Finset F} {f g : F → F}
    {P : F → F[X]} {v : E → F[X]} {d : F[X]} {k t : ℕ}
    (hn : 2*E.card+k+t ≤ D.card)
    (hZ : E.card + 1 < Z.card)
    (hp : ∀ z ∈ Z, (P z).natDegree < k)
    (herr : ∀ z ∈ Z, ∀ x ∈ D,
      (loc E v d z).eval x * (f x + z*g x - (P z).eval x) = 0)
    (hv : ∀ j, (v j).natDegree ≤ E.card) (hd : d.natDegree ≤ E.card)
    (y : E) (a : ℕ) (ha : a ≤ t) (i : E) :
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
theorem iterate (d v b : F[X]) (G : ℕ → F[X]) (t : ℕ) (hd : d ≠ 0) (hg : G 0 = d)
    (he : ∀ a : ℕ, a ≤ t → d * G (a+1) = v*b*G a) :
    d^t * G (t+1) = v^(t+1)*b^(t+1) := by
  induction t with
  | zero =>
    simp only [pow_zero,one_mul,Nat.zero_add,pow_one]
    apply mul_left_cancel₀ hd
    rw [he 0 le_rfl, hg, mul_comm]
  | succ t ih =>
    have h := ih (fun a ha => he a (by omega))
    calc
      _ = d^t * (d * G (t+1+1)) := by rw [pow_succ d,mul_assoc]
      _ = d^t * (v*b*G (t+1)) := by rw [he _ le_rfl]
      _ = v*b*(d^t * G (t+1)) := by ring
      _ = _ := by rw [h,pow_succ v (t+1),pow_succ b (t+1)]; ring

omit [DecidableEq F] in
theorem power_form (d v : F[X]) (c : F) (G : ℕ → F[X]) (m t : ℕ) (hd : d ≠ 0)
    (hc : c ≠ 0) (hg : G 0 = d) (hm : (G (t+1)).natDegree ≤ m)
    (he : ∀ a : ℕ, a ≤ t → d * G (a+1) = v*C c*G a) :
    ∃ w : F[X], w.natDegree ≤ m ∧ v^(t+1) = d^t*w := by
  refine ⟨C ((c^(t+1))⁻¹) * G (t+1), (natDegree_C_mul_le _ _).trans hm,?_⟩
  have h := iterate d v (C c) G t hd hg he
  calc
    _ = C ((c^(t+1))⁻¹) * (v^(t+1)*C c^(t+1)) := by
      rw [← map_pow, mul_comm (v^(t+1)), ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ (pow_ne_zero _ hc), map_one, one_mul]
    _ = _ := by rw [← h]; ring

end MCA.Higher

namespace MCA.Higher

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

theorem normalize_power [Fintype I] (d : F[X]) (v : I → F[X]) (m t : ℕ)
    (hd : d ≠ 0) (hdm : d.natDegree ≤ m)
    (hc : ∀ i, ∃ w : F[X], w.natDegree ≤ m ∧ v i ^ (t+1) = d ^ t * w) :
    ∃ (h c : F[X]) (u : I → F[X]), h ≠ 0 ∧ d = h*c ∧ (∀ i, v i = h*u i) ∧
      (t+1)*c.natDegree ≤ m ∧ ∀ i, (t+1)*(u i).natDegree ≤ m := by
  have hp (i : I) : d ^ t ∣ v i ^ (t+1) := by
    obtain ⟨w, _, hw⟩ := hc i
    exact ⟨w, hw⟩
  obtain ⟨h, hhd, hhv, hph⟩ := common_power_factor hd
    (pow_dvd_pow d (Nat.le_succ t)) v hp Finset.univ
  have hh := ne_zero_of_dvd_ne_zero hd hhd
  obtain ⟨c, hdc⟩ := hhd
  have hu (i : I) : ∃ u, v i = h*u := hhv i (Finset.mem_univ i)
  choose u hu using hu
  refine ⟨h, c, u, hh, hdc, hu, ?_, ?_⟩
  · have hc' : c ≠ 0 := right_ne_zero_of_mul (hdc ▸ hd)
    have hcdeg := natDegree_le_of_dvd hph (pow_ne_zero (t+1) hh)
    rw [natDegree_pow, natDegree_pow] at hcdeg
    have he := congrArg natDegree hdc
    rw [natDegree_mul hh hc'] at he
    rw [Nat.succ_mul] at hcdeg
    rw [Nat.succ_mul]
    have ht := congrArg (t * ·) he
    simp only [Nat.mul_add] at ht
    omega
  · intro i
    by_cases hi : u i = 0
    · simp [hi]
    obtain ⟨w, hw, he⟩ := hc i
    rw [hu i, mul_pow] at he
    have hw' : w ≠ 0 := right_ne_zero_of_mul (he ▸
      mul_ne_zero (pow_ne_zero (t+1) hh) (pow_ne_zero (t+1) hi))
    have hdeg := congrArg natDegree he
    rw [natDegree_mul (pow_ne_zero (t+1) hh) (pow_ne_zero (t+1) hi),
      natDegree_mul (pow_ne_zero t hd) hw', natDegree_pow, natDegree_pow, natDegree_pow] at hdeg
    have hbound := natDegree_le_of_dvd hph (pow_ne_zero (t+1) hh)
    rw [natDegree_pow, natDegree_pow] at hbound
    change t * d.natDegree ≤ (t+1)*h.natDegree at hbound
    omega

end MCA.Higher

namespace MCA.Higher
open Polynomial
variable {F : Type*} [Field F] [DecidableEq F]

theorem shift_power {D E Z : Finset F} {f g : F → F}
    {P : F → F[X]} {v : E → F[X]} {k t : ℕ}
    (hn : 2*E.card+k+t ≤ D.card) (hZ : E.card+1 < Z.card)
    (hp : ∀ z ∈ Z, (P z).natDegree < k)
    (herr : ∀ z ∈ Z, ∀ x ∈ D,
      (loc E v (gram D E f g).det z).eval x * (f x + z*g x - (P z).eval x) = 0)
    (hv : ∀ j, (v j).natDegree ≤ E.card)
    (hd : (gram D E f g).det.natDegree ≤ E.card)
    (hd0 : (gram D E f g).det ≠ 0) (y : E) :
    ∃ w : F[X], w.natDegree ≤ E.card ∧ v y^(t+1) = (gram D E f g).det^t * w := by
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
  have hdeg := cofactorDetDegree (M (t+1)) (fun _ _ => moment_degree _ _ _ _ _)
  rw [Fintype.card_coe] at hdeg
  refine power_form _ _ c (fun a => (M a).det) _ t hd0 hc (by rw [h0]) hdeg ?_
  intro a ha
  have hh := shift_det_ring (M a) (M (a+1)) (b a) v
    (fun j => C (wt E j.val)) (fun j => C (j.val-y.val))
    (gram D E f g).det y (by simp) (shift_recur D E f g y a)
    (transfer hn hZ hp herr hv hd y a ha)
  rw [hh]
  unfold c
  rw [map_mul,map_neg,map_prod]
  ring

theorem thin_locator {D E Z : Finset F} {f g : F → F} {P : F → F[X]} {k t : ℕ} {z₀ : F}
    (hn : 2*E.card+k+t ≤ D.card) (hZ : E.card+1 < Z.card) (hz : z₀ ∈ Z)
    (hp : ∀ z ∈ Z, (P z).natDegree < k)
    (hE : E = errors D f g (P z₀) z₀)
    (hmax : ∀ z ∈ Z, (errors D f g (P z) z).card ≤ E.card) :
    ∃ (u : E → F[X]) (c : F[X]), c.eval z₀ ≠ 0 ∧
      (∀ x, (locAt E u c x).natDegree ≤ E.card/(t+1)) ∧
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
  obtain ⟨h,c,u,hh,hdc,hu,hc,hud⟩ := normalize_power G.det v E.card t hd hdg
    (shift_power hn hZ hp herr hv hdg hd)
  refine ⟨u,c,?_,?_,?_⟩
  · rw [hdc,eval_mul] at hd0
    exact right_ne_zero_of_mul hd0
  · intro x
    apply natDegree_add_le_of_degree_le
    · apply natDegree_sum_le_of_forall_le
      intro i _
      have := hud i
      apply (natDegree_mul_C_le _ _).trans
      rwa [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    · apply (natDegree_mul_C_le _ _).trans
      rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
      exact hc
  · intro i
    change (∑ j, G i j * u j) + b i * c = 0
    apply mul_left_cancel₀ hh
    rw [mul_zero, mul_add, Finset.mul_sum]
    have e := heq i
    simp only [hu,hdc] at e
    simpa only [mul_left_comm] using e

end MCA.Higher

namespace MCA.Higher
open Polynomial
variable {F : Type*} [Field F]

/-- The uniform bound, allowing arbitrary spare moments and any admissible test order.
    Constant locators only need the first alternative. -/
theorem power_upper {k r t d : ℕ} {D Z : Finset F} {f g : F → F}
    (ht : d*r + (d+1)*(k-1) < d*D.card) (hn : 2*r+k+t ≤ D.card)
    (hb : ∀ z ∈ Z, Bad k r D f g z) :
    Z.card ≤ r+1 ∨ (r/(t+1) ≠ 0 ∧ Z.card ≤ (d+1)*(r/(t+1)+1)) := by
  classical
  by_contra! hmany
  obtain ⟨hZ1,hZ2⟩ := hmany
  have hZ : Z.Nonempty := Finset.card_pos.mp (by omega)
  apply hZ1.not_ge
  obtain ⟨P,hp⟩ := choose_fits hb
  obtain ⟨z₀,hz₀,hmax⟩ := Z.exists_max_image
    (fun z => (errors D f g (P z) z).card) hZ
  let E := errors D f g (P z₀) z₀
  have hE : E.card ≤ r := (hp z₀ hz₀).2
  have hED : E ⊆ D := Finset.filter_subset _ _
  have hP (z : F) (hz : z ∈ Z) := (hp z hz).1
  have hD : 2*r+k ≤ D.card := by omega

  by_cases he : E.card = 0
  · apply tail_bound hD hb hED hE P hP
    intro z hz x hx _
    by_contra h
    have hm : (errors D f g (P z) z).card ≤ E.card := hmax z hz
    have := Finset.card_pos.mpr
      (show (errors D f g (P z) z).Nonempty from ⟨x, Finset.mem_filter.mpr ⟨hx,h⟩⟩)
    omega
  obtain ⟨u,c,hc,ha,heq⟩ := thin_locator (t := t) (D := D) (E := E) (f := f) (g := g)
    (by omega) (by omega) hz₀ hP rfl hmax
  let L := loc E u c
  let A := locAt E u c
  have hL (z : F) : (L z).natDegree ≤ E.card := degree_loc E u c z
  have hA (x : F) (_ : x ∈ D) : (A x).natDegree ≤ r/(t+1) :=
    (ha x).trans (Nat.div_le_div_right hE)
  have hal (x : F) (_ : x ∈ D) (z : F) : (A x).eval z = (L z).eval x :=
    eval_locAt E u c x z
  have herr (z : F) (hz : z ∈ Z) : ∀ x ∈ D,
      (L z).eval x * (f x + z*g x - (P z).eval x) = 0 :=
    root_force hD (hP z hz) hE (hL z) (hmax z hz)
      (fun i => loc_equation D E f g u c (basic E i) (heq i) z)
  have hs (x : F) (hx : x ∈ E) : f x + z₀*g x ≠ (P z₀).eval x :=
    (Finset.mem_filter.mp hx).2
  have hzA (y : F) (hy : y ∈ E) : A y = 0 := by
    by_cases hv : r/(t+1) = 0
    · apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ {z₀}
      · intro z hz
        obtain rfl := Finset.mem_singleton.mp hz
        rw [hal y (hED hy) z]
        exact (mul_eq_zero.mp (herr z hz₀ y (hED hy))).resolve_right (sub_ne_zero.mpr (hs y hy))
      · rw [Finset.card_singleton]
        have := hA y (hED hy)
        omega
    refine Power.force_position (L := L) (d := d) ?_ ?_ hA hal herr
      (hZ2 hv) hz₀ (loc_ne_zero E u c z₀ hc) hED (hL z₀) hs y hy
    · intro z hz
      have := hL z
      have := hP z hz
      omega
    · intro z hz
      exact lt_of_le_of_lt (Nat.add_le_add
        (Nat.mul_le_mul_left d ((hL z).trans hE))
        (Nat.mul_le_mul_left (d+1) (show (P z).natDegree ≤ k-1 by have := hP z hz; omega))) ht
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

end MCA.Higher
#print axioms MCA.Higher.power_upper
