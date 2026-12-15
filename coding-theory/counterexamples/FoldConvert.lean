import OrbitSep
import InterleavedLists

/-!
# Two consequences of a list with one extra degree

An evaluation away from the domain separates the messages and produces
bad slopes. Shortening at a popular domain position instead produces a
list of distinct degree-bounded messages at every interleaving depth.
-/

namespace MCA.Fold
open Polynomial

private theorem differences {F I : Type*} [Field F] (P : I → F[X])
    (α : F) {k : ℕ} (hk : 0 < k) :
    ∃ Q : I → F[X], ∀ i,
      P i - C ((P i).eval α) = (X - C α) * Q i ∧
      ((P i).natDegree ≤ k → (Q i).natDegree < k) := by
  refine Classical.axiomOfChoice (β := fun _ : I => F[X])
    (r := fun i Q => P i - C ((P i).eval α) = (X - C α) * Q ∧
      ((P i).natDegree ≤ k → Q.natDegree < k)) ?_
  intro i
  have hr : (P i - C ((P i).eval α)).IsRoot α := by
    rw [IsRoot.def, eval_sub, eval_C, sub_self]
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr hr
  refine ⟨Q,hQ,?_⟩
  intro h
  by_cases hQ0 : Q = 0
  · simpa [hQ0] using hk
  have hd := natDegree_sub_le (P i) (C ((P i).eval α))
  rw [hQ, natDegree_mul (X_sub_C_ne_zero _) hQ0, natDegree_X_sub_C, natDegree_C] at hd
  omega

theorem both {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq I]
    (D : Finset F) (A : Finset I) (P : I → F[X]) (W : F → F) (S : I → Finset F)
    {k a L : ℕ} (hk : 0 < k) (ha : k < a)
    (hsize : D.card + A.card*A.card*k < Fintype.card F)
    (hL : (L-1)*D.card < A.card*a) (hi : Set.InjOn P ↑A)
    (hp : ∀ i ∈ A, (P i).natDegree ≤ k ∧ S i ⊆ D ∧ a ≤ (S i).card ∧
      ∀ x ∈ S i, (P i).eval x = W x) :
    (∃ (f g : F → F) (Z : Finset F), Z.card = A.card ∧
      ∀ z ∈ Z, Bad k (D.card-a) D f g z) ∧
    ∀ m : ℕ, 0 < m → ¬ ListWithin m k (D.card-(a-1)) D (L-1) := by
  classical
  constructor
  · obtain ⟨α,hα,hinj⟩ := Orbit.separate D A P hi (fun i h => (hp i h).1) hsize
    obtain ⟨Q,hQ⟩ := differences P α hk
    let z := fun i => (P i).eval α
    let f := fun x => W x / (x - α)
    let g := fun x => -(1 / (x - α))
    refine ⟨f,g,A.image z,Finset.card_image_iff.mpr hinj,?_⟩
    intro b hb
    obtain ⟨i,hiA,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hdeg,hsub,hcard,heval⟩ := hp i hiA
    have hden (x : F) (hx : x ∈ S i) : x - α ≠ 0 := by
      exact sub_ne_zero.mpr (fun h => hα (h ▸ hsub hx))
    refine ⟨S i,hsub,by omega,⟨Q i,(hQ i).2 hdeg,?_⟩,?_⟩
    · intro x hx
      have he := congrArg (eval x) (hQ i).1
      rw [eval_sub, eval_C, heval x hx, eval_mul, eval_sub, eval_X, eval_C] at he
      dsimp [f,g,z]
      rw [mul_neg, ← sub_eq_add_neg, ← mul_div_assoc, mul_one, ← sub_div,
        div_eq_iff (hden x hx), mul_comm ((Q i).eval x)]
      exact he
    · rintro ⟨_,R,hR,hRe⟩
      have hzero : (X - C α) * R + 1 = 0 := by
        apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (S i)
        · intro x hx
          rw [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one, ← hRe x hx]
          dsimp [g]
          rw [mul_neg, mul_div_cancel₀ _ (hden x hx), neg_add_cancel]
        · have hmul := natDegree_mul_le (p := X - C α) (q := R)
          rw [natDegree_X_sub_C] at hmul
          apply lt_of_le_of_lt (natDegree_add_le _ _)
          rw [natDegree_one]
          omega
      have hfalse := congrArg (eval α) hzero
      simp at hfalse
  · let T := fun x => A.filter (fun i => x ∈ S i)
    have hpop : ∃ x ∈ D, L-1 < (T x).card := by
      by_contra h
      have hbound (x : F) (hx : x ∈ D) : (T x).card ≤ L-1 :=
        le_of_not_gt (fun ht => h ⟨x,hx,ht⟩)
      apply hL.not_ge
      calc
        A.card*a = ∑ _i ∈ A, a := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ A, ∑ x ∈ D, if x ∈ S i then 1 else (0 : ℕ) := by
          apply Finset.sum_le_sum
          intro i hiA
          obtain ⟨_,hsub,hcard,_⟩ := hp i hiA
          rw [Finset.sum_boole, Nat.cast_id]
          exact hcard.trans (Finset.card_le_card
            (fun _ hx => Finset.mem_filter.mpr ⟨hsub hx,hx⟩))
        _ ≤ ∑ _x ∈ D, (L-1) := by
          rw [Finset.sum_comm]
          apply Finset.sum_le_sum
          intro x hx
          rw [Finset.sum_boole, Nat.cast_id]
          exact hbound x hx
        _ = _ := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    obtain ⟨α,_,hcount⟩ := hpop
    obtain ⟨Q,hQ⟩ := differences P α hk
    have hdiff (i : I) (hit : i ∈ T α) : P i - C (W α) = (X - C α) * Q i := by
      obtain ⟨hiA,hα⟩ := Finset.mem_filter.mp hit
      exact (hp i hiA).2.2.2 α hα ▸ (hQ i).1
    intro m hm hwithin
    let w : F → Fin m → F := fun x _ => (W x - W α) / (x - α)
    let U : I → Fin m → F[X] := fun i _ => Q i
    have hinj : Set.InjOn U ↑(T α) := by
      intro i hit j hjt h
      have he : Q i = Q j := congrFun h ⟨0,hm⟩
      apply hi (Finset.mem_filter.mp hit).1 (Finset.mem_filter.mp hjt).1
      have heq : P i - C (W α) = P j - C (W α) := by
        rw [hdiff i hit, hdiff j hjt, he]
      exact sub_left_injective heq
    have hcard := hwithin w ((T α).image U) (by
      intro V hV
      obtain ⟨i,hit,rfl⟩ := Finset.mem_image.mp hV
      obtain ⟨hiA,hα⟩ := Finset.mem_filter.mp hit
      obtain ⟨hdeg,hsub,hcard,heval⟩ := hp i hiA
      refine ⟨fun _ => (hQ i).2 hdeg,(S i).erase α,
        (Finset.erase_subset _ _).trans hsub,?_,?_⟩
      · rw [Finset.card_erase_of_mem hα]
        omega
      intro x hx _
      obtain ⟨hne, hxs⟩ := Finset.mem_erase.mp hx
      have he := congrArg (eval x) (hdiff i hit)
      rw [eval_sub, eval_C, heval x hxs, eval_mul, eval_sub, eval_X, eval_C] at he
      dsimp [w,U]
      rw [div_eq_iff (sub_ne_zero.mpr hne), mul_comm ((Q i).eval x)]
      exact he)
    rw [Finset.card_image_iff.mpr hinj] at hcard
    exact hcount.not_ge hcard

end MCA.Fold

#print axioms MCA.Fold.both
