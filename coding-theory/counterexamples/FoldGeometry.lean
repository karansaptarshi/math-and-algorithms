import SmoothExamples

/-!
# Power-of-two folding on the projected multiplicative circle

The map u ↦ (u+u⁻¹)/2 identifies only inverse pairs. The coset
assumption rules these pairs out. Iterating the double-angle
identity gives a polynomial with equal-sized fibers.
-/

namespace MCA.Fold

open Polynomial

variable {F : Type*} [Field F]

private def tracePoint (u : F) : F := (u + u⁻¹) / 2

private theorem tracePoint_eq (h2 : (2 : F) ≠ 0) {u v : F}
    (hu : u ≠ 0) (hv : v ≠ 0) (he : tracePoint u = tracePoint v) :
    u = v ∨ u*v = 1 := by
  have h := (div_left_inj₀ h2).mp he
  have heq : (u-v)*(u*v-1) = 0 := by
    calc
      _ = ((u+u⁻¹)-(v+v⁻¹)) * (u*v) := by field_simp; ring
      _ = 0 := by rw [h, sub_self, zero_mul]
  exact (mul_eq_zero.mp heq).imp sub_eq_zero.mp sub_eq_zero.mp

private theorem tracePoint_sq (h2 : (2 : F) ≠ 0) (u : F) (hu : u ≠ 0) :
    2 * tracePoint u ^ 2 - 1 = tracePoint (u^2) := by
  unfold tracePoint
  field_simp
  ring

private theorem fold_poly (h2 : (2 : F) ≠ 0) (r : ℕ) :
    ∃ P : F[X], P.natDegree = 2^r ∧
    ∀ u : F, u ≠ 0 → P.eval (tracePoint u) = tracePoint (u^(2^r)) := by
  induction r with
  | zero => exact ⟨X, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨P, hP, hval⟩ := ih
    refine ⟨C 2 * P^2 - C 1, ?_, ?_⟩
    · rw [natDegree_sub_C, natDegree_C_mul h2, natDegree_pow, hP, pow_succ, Nat.mul_comm]
    · intro u hu
      rw [eval_sub, eval_mul, eval_C, eval_pow, eval_C, hval u hu,
        tracePoint_sq h2 _ (pow_ne_zero _ hu), ← pow_mul, ← pow_succ]

private theorem fiber_max (P : F[X]) (hP : 0 < P.natDegree) (T : Finset F)
    (y : F) (hall : ∀ x ∈ T, P.eval x = y) : T.card ≤ P.natDegree := by
  by_contra! hc
  have heq : P = C y := by
    apply eq_of_natDegree_lt_card_of_eval_eq' P (C y) T
    · intro x hx
      rw [eval_C, hall x hx]
    · rw [natDegree_C, max_eq_left (Nat.zero_le _)]
      exact hc
  rw [heq, natDegree_C] at hP
  exact Nat.lt_irrefl _ hP

private theorem uniform_fibers [DecidableEq F]
    (D : Finset F) (P : F[X]) (hD : D.card = 2097152) (hd : P.natDegree = 2048)
    (hsize : (D.image (fun x => P.eval x)).card ≤ 1024) :
    (D.image (fun x => P.eval x)).card = 1024 ∧
    ∀ y ∈ D.image (fun x => P.eval x), (D.filter fun x => P.eval x = y).card = 2048 := by
  let T := D.image fun x => P.eval x
  let cnt := fun y => (D.filter fun x => P.eval x = y).card
  have hsum : 2097152 = ∑ y ∈ T, cnt y :=
    hD.symm.trans (Finset.card_eq_sum_card_image (fun x => P.eval x) D)
  have hle (y : F) (_ : y ∈ T) : cnt y ≤ 2048 := by
    rw [← hd]
    exact fiber_max P (by omega) _ y (fun _ hx => (Finset.mem_filter.mp hx).2)
  have htot : (∑ y ∈ T, cnt y) ≤ ∑ _y ∈ T, (2048 : ℕ) := Finset.sum_le_sum hle
  have he : (∑ _y ∈ T, (2048 : ℕ)) = T.card * 2048 := by
    rw [Finset.sum_const, smul_eq_mul]
  change T.card ≤ 1024 at hsize
  have hcard : T.card = 1024 := by omega
  refine ⟨hcard, ?_⟩
  intro y hy
  apply Nat.le_antisymm (hle y hy)
  by_contra! hlt
  have h := Finset.sum_lt_sum hle ⟨y,hy,hlt⟩
  omega

theorem geometry [DecidableEq F] (h2 : (2:F) ≠ 0) (g : F) (hg : g ≠ 0)
    (hg1 : g^(2147483647+1) = 1) (hng : g^(2*2097152) ≠ 1)
    (hn : (nthRootsFinset 2097152 (1:F)).card = 2097152) :
    let D := (nthRootsFinset 2097152 (1:F)).image (fun x => (g*x + (g*x)⁻¹) / 2)
    D.card = 2097152 ∧ ∃ P : F[X], P.natDegree = 2048 ∧
      (D.image (fun x => P.eval x)).card = 1024 ∧
      (∀ y ∈ D.image (fun x => P.eval x), (D.filter fun x => P.eval x = y).card = 2048) ∧
      ∀ y ∈ D.image (fun x => P.eval x), ∃ v : F, v^(2147483647+1) = 1 ∧ v ≠ 0 ∧
        y = (v^2+(v^2)⁻¹)/2 ∧ y ≠ 1 ∧ y ≠ -1 := by
  intro D
  let S := nthRootsFinset 2097152 (1:F)
  have hs (x : F) (hx : x ∈ S) : x ^ 2097152 = 1 :=
    (mem_nthRootsFinset (by decide : 0 < 2097152) _).mp hx
  have hnz (x : F) (hx : x ∈ S) : g*x ≠ 0 := by
    apply mul_ne_zero hg
    intro he
    have h := hs x hx
    rw [he, zero_pow (by decide : 2097152 ≠ 0)] at h
    exact zero_ne_one h
  have hcoset (x : F) (hx : x ∈ S) : (g*x)^2097152 = g^2097152 := by
    rw [mul_pow, hs x hx, mul_one]
  have hprod (x y : F) (hx : x ∈ S) (hy : y ∈ S) : g*x*(g*y) ≠ 1 := by
    intro he
    apply hng
    have h := congrArg (fun w : F => w^2097152) he
    rw [mul_pow, hcoset _ hx, hcoset _ hy, one_pow] at h
    rw [pow_mul', sq]
    exact h
  have hD : D.card = 2097152 := by
    apply Eq.trans _ hn
    apply Finset.card_image_iff.mpr
    intro x hx y hy he
    exact mul_left_cancel₀ hg ((tracePoint_eq h2 (hnz x hx) (hnz y hy) he).resolve_right
      (hprod x y hx hy))
  obtain ⟨P, hd, hp⟩ := fold_poly h2 11
  change P.natDegree = 2048 at hd
  have ht (x : F) (hx : x ∈ S) :
      P.eval (tracePoint (g*x)) = tracePoint ((g*x)^2048) := hp _ (hnz x hx)
  have hpow (x : F) (hx : x ∈ S) : ((g*x)^2048)^1024 = g^2097152 := by
    rw [← pow_mul]
    exact hcoset x hx
  have hsize : (D.image (fun x => P.eval x)).card ≤ 1024 := by
    let U := nthRootsFinset 1024 (g^2097152)
    have hsub : D.image (fun x => P.eval x) ⊆ U.image tracePoint := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_image.mpr ⟨(g*x)^2048,
        (mem_nthRootsFinset (by decide : 0 < 1024) _).mpr (hpow x hx), (ht x hx).symm⟩
    have hu : U.card ≤ 1024 := by
      have hdeg : (X^1024 : F[X]).natDegree = 1024 := by rw [natDegree_pow, natDegree_X, mul_one]
      rw [← hdeg]
      apply fiber_max _ (by omega) _ (g^2097152)
      intro x hx
      rw [eval_pow, eval_X]
      exact (mem_nthRootsFinset (by decide : 0 < 1024) _).mp hx
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hu)
  obtain ⟨hsize', hfib⟩ := uniform_fibers D P hD hd hsize
  refine ⟨hD, P, hd, hsize', hfib, ?_⟩
  intro y hy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  have hz : ((g*x)^2048)^2 ≠ 1 := by
    intro he
    apply hng
    rw [pow_mul', ← hpow x hx, ← pow_mul, Nat.mul_comm, pow_mul, he, one_pow]
  have hval : P.eval ((g*x + (g*x)⁻¹)/2) = tracePoint ((g*x)^2048) := ht x hx
  rw [hval]
  refine ⟨(g*x)^1024, ?_, pow_ne_zero _ (hnz x hx), ?_, ?_⟩
  · have hu : (g*x)^(2147483647+1) = 1 := by
      rw [show 2147483647+1 = 2097152*1024 by decide, pow_mul, hcoset _ hx, ← pow_mul]
      exact hg1
    rw [← pow_mul, Nat.mul_comm, pow_mul, hu, one_pow]
  · change tracePoint ((g*x)^2048) = tracePoint (((g*x)^1024)^2)
    rw [← pow_mul]
  · suffices ∀ z : F, z^2 ≠ 1 → z ≠ 1 ∧ z ≠ -1 by
      apply this
      intro he
      have hs' := tracePoint_sq h2 _ (pow_ne_zero 2048 (hnz x hx))
      rw [he, mul_one, show (2:F)-1=1 by ring] at hs'
      have h1 : tracePoint (1:F) = 1 := by
        unfold tracePoint
        rw [inv_one, div_eq_iff h2]
        ring
      have h := tracePoint_eq h2 (pow_ne_zero 2 (pow_ne_zero 2048 (hnz x hx)))
        one_ne_zero (hs'.symm.trans h1.symm)
      rw [mul_one] at h
      exact hz (h.elim id id)
    intro z h
    constructor
    · intro he
      exact h (by rw [he, one_pow])
    · intro he
      exact h (by rw [he, neg_sq, one_pow])

end MCA.Fold

#print axioms MCA.Fold.geometry
