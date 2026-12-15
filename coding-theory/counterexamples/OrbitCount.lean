import SmoothExamples

/-!
# A list on a small cyclic group with prescribed coefficients

The construction follows the orbit pencil in the Proximity Prize repository.
All parameters, including the base and larger fields, are variable here.
-/
namespace MCA.Orbit
open Polynomial
variable {K : Type*} [Field K] [DecidableEq K]

private theorem large_fiber {I A : Type*} [DecidableEq A] (S : Finset I) (E : Finset A)
    (key : I → A) (hk : ∀ x ∈ S, key x ∈ E) {L : ℕ} (hc : (L-1)*E.card < S.card) :
    ∃ U : Finset I, U ⊆ S ∧ U.card = L ∧ ∀ x ∈ U, ∀ y ∈ U, key x = key y := by
  have hex : ∃ y ∈ E, L ≤ (S.filter fun x => key x = y).card := by
    by_contra! h
    have hs := Finset.card_eq_sum_card_fiberwise (s := S) (t := E) (f := key)
      (fun _ hx => hk _ hx)
    apply hc.not_ge
    calc
      S.card = _ := hs
      _ ≤ ∑ _ ∈ E, (L-1) := Finset.sum_le_sum fun y hy => by have := h y hy; omega
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨y,_,hy⟩ := hex
  obtain ⟨U,hu,hc'⟩ := Finset.exists_subset_card_eq hy
  exact ⟨U,hu.trans (Finset.filter_subset _ _),hc',fun _ hx _ hz =>
    (Finset.mem_filter.mp (hu hx)).2.trans (Finset.mem_filter.mp (hu hz)).2.symm⟩

noncomputable def V (U : Finset K) := Lagrange.nodal U id

omit [DecidableEq K] in
theorem evalV (U : Finset K) (x : K) : (V U).eval x = 0 ↔ x ∈ U := by
  classical
  simp [V,Lagrange.nodal,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]

omit [DecidableEq K] in
theorem constV (U : Finset K) : (V U).coeff 0 = (-1:K)^U.card * ∏ y ∈ U, y := by
  rw [coeff_zero_eq_eval_zero]
  simp only [V,Lagrange.nodal,eval_prod,eval_sub,eval_X,eval_C,id_eq,zero_sub]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  simp

omit [DecidableEq K] in
theorem degree_div (U W : Finset K) {u m : ℕ} (hu : U.card = u) (hw : W.card = u)
    (ht : ∀ i : Fin (u-m-2), (V U).coeff (m+2+i.val) = (V W).coeff (m+2+i.val)) :
    (V U - V W).divX.natDegree ≤ m := by
  have hd : (V U).natDegree = u := Lagrange.natDegree_nodal.trans hu
  have he : (V W).natDegree = u := Lagrange.natDegree_nodal.trans hw
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_divX, coeff_sub, sub_eq_zero]
  rcases lt_trichotomy (j+1) u with h|h|h
  · have hh := ht ⟨j+1-(m+2),by omega⟩
    simpa only [show m+2+(j+1-(m+2)) = j+1 by omega] using hh
  · have h1 := (show (V U).Monic from Lagrange.nodal_monic).coeff_natDegree
    have h2 := (show (V W).Monic from Lagrange.nodal_monic).coeff_natDegree
    rw [hd] at h1
    rw [he] at h2
    rw [h,h1,h2]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : (V U).natDegree < j+1),
        coeff_eq_zero_of_natDegree_lt (by omega : (V W).natDegree < j+1)]

variable [Fintype K]

/-- The quotient list costs one small-group label and u-m-2 base-field labels. -/
theorem quotient_list (E : Finset K) {s u m L : ℕ}
    (hs : 0 < s) (he : E = nthRootsFinset s 1) (hc : E.card = s)
    (hL : 0 < L) (hnum : (L-1)*(Fintype.card K^(u-m-2)*s) < (s-1).choose u) :
    ∃ (A : Finset (Finset K)) (P : Finset K → K[X]) (C₀ : K[X]),
      A.card = L ∧ Set.InjOn P ↑A ∧ ∀ U ∈ A,
        U ⊆ E.erase 1 ∧ U.card = u ∧ (P U).natDegree ≤ m ∧
        ∀ y ∈ U, (P U).eval y = C₀.eval y / y := by
  classical
  have root (x : K) : x ∈ E ↔ x^s = 1 := by rw [he,mem_nthRootsFinset hs]
  have h1 : 1 ∈ E := (root _).mpr (one_pow s)
  let S := (E.erase 1).powersetCard u
  let top := fun (U : Finset K) (i : Fin (u-m-2)) => (V U).coeff (m+2+i.val)
  let key := fun U => (top U, ∏ y ∈ U, y)
  let labels := (Finset.univ : Finset (Fin (u-m-2) → K)) ×ˢ E
  have hk (U : Finset K) (hU : U ∈ S) : key U ∈ labels := by
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _,(root _).mpr ?_⟩
    change (∏ y ∈ U, y)^s = 1
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun y hy =>
      (root _).mp (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hU).1 hy)).2
  have hh : (L-1)*labels.card < S.card := by
    rw [show labels.card = Fintype.card K^(u-m-2)*s by
      rw [Finset.card_product, Finset.card_univ,Fintype.card_fun,Fintype.card_fin,hc],
      Finset.card_powersetCard, Finset.card_erase_of_mem h1, hc]
    exact hnum
  obtain ⟨A,hA,ha,hkey⟩ := large_fiber S labels key hk hh
  obtain ⟨U₀,h₀⟩ := Finset.card_pos.mp (hL.trans_eq ha.symm)
  have hmem (U) (hU : U ∈ A) : U ⊆ E.erase 1 ∧ U.card = u :=
    Finset.mem_powersetCard.mp (hA hU)
  let P := fun U => (V U₀ - V U).divX
  have hprod (U) (hU : U ∈ A) : P U * X = V U₀ - V U := by
    have hk' : (∏ y ∈ U₀, y) = ∏ y ∈ U, y := congrArg Prod.snd (hkey U₀ h₀ U hU)
    have h := divX_mul_X_add (V U₀ - V U)
    rw [coeff_sub,constV,constV,hk',(hmem _ h₀).2,(hmem _ hU).2,sub_self,map_zero,add_zero] at h
    exact h
  refine ⟨A,P,V U₀,ha,?_,?_⟩
  · intro U hU W hW h
    have hv : V U = V W := sub_right_injective
      ((hprod U hU).symm.trans (by rw [h,hprod W hW]))
    ext x
    rw [← evalV,← evalV,hv]
  · intro U hU
    refine ⟨(hmem U hU).1,(hmem U hU).2,
      degree_div U₀ U (hmem _ h₀).2 (hmem _ hU).2 ?_,?_⟩
    · exact fun i => congrFun (congrArg Prod.fst (hkey U₀ h₀ U hU)) i
    intro y hy
    have hy' : y ≠ 0 := by
      have h := (root _).mp (Finset.mem_erase.mp ((hmem U hU).1 hy)).2
      intro hy0
      rw [hy0,zero_pow (by omega)] at h
      exact zero_ne_one h
    apply (eq_div_iff hy').mpr
    have h := congrArg (fun R : K[X] => R.eval y) (hprod _ hU)
    simpa only [eval_mul,eval_X,eval_sub,(evalV U y).mpr hy,sub_zero] using h

end MCA.Orbit
#print axioms MCA.Orbit.quotient_list
