import OrbitCount

/-!
# Pulling agreement sets back along a polynomial map

If the fibers have size h and the map has degree h, composition
multiplies agreement counts by h and degree bounds by h.
-/

namespace MCA.Fold
open Polynomial

theorem fold_lift {F I : Type*} [Field F] [DecidableEq F]
    (D : Finset F) (φ : F[X]) (A : Finset I) (P : I → F[X]) (W : F → F)
    (S : I → Finset F) {m h u : ℕ} (hh : 0 < h) (hd : φ.natDegree = h)
    (hf : ∀ y ∈ D.image (fun x => φ.eval x), (D.filter fun x => φ.eval x = y).card = h)
    (hi : Set.InjOn P ↑A)
    (hp : ∀ i ∈ A, (P i).natDegree ≤ m ∧ S i ⊆ D.image (fun x => φ.eval x) ∧
      (S i).card = u ∧ ∀ x ∈ S i, (P i).eval x = W x) :
    ∃ (P' : I → F[X]) (W' : F → F) (S' : I → Finset F), Set.InjOn P' ↑A ∧
      ∀ i ∈ A, (P' i).natDegree ≤ m*h ∧ S' i ⊆ D ∧ u*h ≤ (S' i).card ∧
        ∀ x ∈ S' i, (P' i).eval x = W' x := by
  refine ⟨fun i => (P i).comp φ, fun x => W (φ.eval x),
    fun i => D.filter (fun x => φ.eval x ∈ S i), ?_, ?_⟩
  · intro i ha j hb heq
    apply hi ha hb
    have hzero : (P i - P j).comp φ = 0 := by
      rw [sub_comp, show (P i).comp φ = (P j).comp φ from heq, sub_self]
    apply sub_eq_zero.mp
    apply (comp_eq_zero_iff.mp hzero).resolve_right
    intro hbad
    have he := congrArg natDegree hbad.2
    rw [hd, natDegree_C] at he
    omega
  · intro i ha
    obtain ⟨hdeg, hsub, hcard, hagree⟩ := hp i ha
    refine ⟨?_, Finset.filter_subset _ _, ?_, ?_⟩
    · rw [natDegree_comp, hd]
      exact Nat.mul_le_mul_right h hdeg
    · rw [← Finset.sum_card_fiberwise_eq_card_filter D (S i) (fun x => φ.eval x)]
      apply le_of_eq
      calc
        _ = ∑ _y ∈ S i, h := by rw [Finset.sum_const, smul_eq_mul, hcard]
        _ = _ := Finset.sum_congr rfl (fun y hy => (hf y (hsub hy)).symm)
    · intro x hx
      rw [eval_comp]
      exact hagree _ (Finset.mem_filter.mp hx).2

end MCA.Fold
