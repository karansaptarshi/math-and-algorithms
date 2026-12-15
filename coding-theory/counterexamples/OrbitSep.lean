import OrbitCount

/-!
# Simultaneous separation by evaluation in a larger field

A single point avoids collisions among all chosen polynomials.
We bound the union over ordered pairs to simplify arithmetic.
-/
namespace MCA.Orbit
open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem separate {I : Type*} [DecidableEq I] (E : Finset F) (A : Finset I)
    (P : I → F[X]) (hp : Set.InjOn P ↑A) {m : ℕ} (hd : ∀ i ∈ A, (P i).natDegree ≤ m)
    (hc : E.card + A.card*A.card*m < Fintype.card F) :
    ∃ α : F, α ∉ E ∧ Set.InjOn (fun i => (P i).eval α) ↑A := by
  let R := fun w : I × I => (P w.1 - P w.2).roots.toFinset
  let T := E ∪ A.offDiag.biUnion R
  have hr (w : I × I) (hw : w ∈ A.offDiag) : (R w).card ≤ m := by
    obtain ⟨h₁,h₂,_⟩ := Finset.mem_offDiag.mp hw
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      ((natDegree_sub_le _ _).trans (max_le (hd w.1 h₁) (hd w.2 h₂))))
  have hbound : T.card < (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]
    apply lt_of_le_of_lt _ hc
    apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add_left
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_sum hr).trans
    rw [Finset.sum_const, smul_eq_mul, Finset.offDiag_card]
    exact Nat.mul_le_mul_right m (Nat.sub_le _ _)
  obtain ⟨α,_,hα⟩ := Finset.exists_mem_notMem_of_card_lt_card hbound
  refine ⟨α,fun h => hα (Finset.mem_union_left _ h),?_⟩
  intro i hi j hj h
  by_contra he
  apply hα
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  refine ⟨(i,j), Finset.mem_offDiag.mpr ⟨hi,hj,he⟩,?_⟩
  have hn : P i - P j ≠ 0 := sub_ne_zero.mpr (fun hh => he (hp hi hj hh))
  change α ∈ (P i - P j).roots.toFinset
  rw [Multiset.mem_toFinset,mem_roots hn, IsRoot.def,eval_sub,sub_eq_zero]
  exact h

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

theorem marked_list (ι : K →+* F) (E : Finset K) {s u m L : ℕ}
    (hs : 0 < s) (he : E = nthRootsFinset s 1) (hc : E.card = s)
    (hL : 0 < L) (hnum : (L-1)*(Fintype.card K^(u-m-2)*s) < (s-1).choose u)
    (hsep : s + L*L*m < Fintype.card F) :
    ∃ (Z : Finset F) (α : F) (W : F → F), Z.card = L ∧ α ∉ E.image ι ∧
      ∀ z ∈ Z, ∃ (P : F[X]) (S : Finset F), P.natDegree ≤ m ∧ P.eval α = z ∧
        S ⊆ (E.image ι).erase 1 ∧ S.card = u ∧ ∀ y ∈ S, P.eval y = W y := by
  obtain ⟨A,P,C₀,ha,hp,h⟩ := quotient_list E hs he hc hL hnum
  let Q := fun U => (P U).map ι
  have hi : Set.InjOn Q ↑A := fun _ hU _ hV hq =>
    hp hU hV (Polynomial.map_injective ι ι.injective hq)
  have hd (U) (hU : U ∈ A) : (Q U).natDegree ≤ m :=
    natDegree_map_le.trans (h U hU).2.2.1
  obtain ⟨α,hα,hj⟩ := separate (E.image ι) A Q hi hd
    (by rwa [Finset.card_image_of_injective _ ι.injective, hc, ha])
  let z := fun U => (Q U).eval α
  refine ⟨A.image z,α,fun x => (C₀.map ι).eval x / x,?_,hα,?_⟩
  · rw [Finset.card_image_iff.mpr hj,ha]
  intro w hw
  obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hsub,hc',_,hev⟩ := h U hU
  refine ⟨Q U,U.image ι,hd U hU,rfl,?_,?_,?_⟩
  · have h' := Finset.image_subset_image (f := ι) hsub
    rwa [Finset.image_erase ι.injective,map_one] at h'
  · rw [Finset.card_image_of_injective _ ι.injective,hc']
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  unfold Q
  dsimp only
  rw [eval_map_apply,eval_map_apply,hev y hy,map_div₀]

end MCA.Orbit
#print axioms MCA.Orbit.marked_list
