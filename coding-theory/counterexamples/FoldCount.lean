import FoldSign

/-!
# A quotient list with two prescribed evaluations
The top coefficients and two values are constrained simultaneously.
No independence assumption on the residue signs is needed.
-/
namespace MCA.Fold
open Polynomial MCA.Orbit
variable {F : Type*} [Field F]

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

theorem two_roots {R : F[X]} (h2 : (2:F) ≠ 0) (h₁ : R.eval 1 = 0) (h₂ : R.eval (-1) = 0) :
    (X-C (1:F))*(X-C (-1:F)) ∣ R := by
  obtain ⟨G,hG⟩ := dvd_iff_isRoot.mpr (show R.IsRoot 1 from h₁)
  rw [hG,eval_mul,eval_sub,eval_X,eval_C] at h₂
  have hne : (-1:F)-1 ≠ 0 := by
    rw [show (-1:F)-1 = -2 by ring]
    exact neg_ne_zero.mpr h2
  have hr : G.IsRoot (-1) := (mul_eq_zero.mp h₂).resolve_left hne
  obtain ⟨P,hP⟩ := dvd_iff_isRoot.mpr hr
  exact ⟨P,by rw [hG,hP,mul_assoc]⟩

theorem upper_deg (U W : Finset F) {u m : ℕ} (hu : U.card = u) (hw : W.card = u)
    (ht : ∀ i : Fin (u-m-3), (V U).coeff (m+3+i.val) = (V W).coeff (m+3+i.val)) :
    (V U - V W).natDegree ≤ m+2 := by
  have hd : (V U).natDegree = u := Lagrange.natDegree_nodal.trans hu
  have he : (V W).natDegree = u := Lagrange.natDegree_nodal.trans hw
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_sub, sub_eq_zero]
  rcases lt_trichotomy j u with h|h|h
  · have hh := ht ⟨j-(m+3),by omega⟩
    simpa only [show m+3+(j-(m+3)) = j by omega] using hh
  · have h1 := (show (V U).Monic from Lagrange.nodal_monic).coeff_natDegree
    have h2 := (show (V W).Monic from Lagrange.nodal_monic).coeff_natDegree
    rw [hd] at h1
    rw [he] at h2
    rw [h,h1,h2]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : (V U).natDegree < j),
        coeff_eq_zero_of_natDegree_lt (by omega : (V W).natDegree < j)]

private theorem bound_roots (n : ℕ) (a : F) : (nthRootsFinset n a).card ≤ n := by
  classical
  rw [nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (card_nthRoots n a)

set_option maxHeartbeats 1200000 in
theorem folded_list {p e m u L : ℕ} [Fact (Nat.Prime p)] [CharP F p] (hpe : p = 2*e+1)
    (h2 : (2:F) ≠ 0) (E : Finset F)
    (he : ∀ y ∈ E, ∃ v : F, v^(p+1) = 1 ∧ v ≠ 0 ∧ y = (v^2+(v^2)⁻¹)/2 ∧ y ≠ 1 ∧ y ≠ -1)
    (hL : 0 < L) (hnum : (L-1)*(p^(u-m-3)*(e*e)) < E.card.choose u) :
    ∃ (A : Finset (Finset F)) (P : Finset F → F[X]) (W : F → F), A.card = L ∧
      Set.InjOn P ↑A ∧ ∀ U ∈ A, (P U).natDegree ≤ m ∧ U ⊆ E ∧ U.card = u ∧
        ∀ y ∈ U, (P U).eval y = W y := by
  classical
  have hp := (Fact.out : Nat.Prime p).one_lt
  have hepos : 0 < e := by omega
  let b := (-(2:F)⁻¹)^e
  let G := ((X^p-X : F[X]).roots.toFinset)
  have hg : G.card ≤ p := by
    have h := card_roots' (X^p-X : F[X])
    rw [natDegree_X_pow_sub_X hp] at h
    exact (Multiset.toFinset_card_le _).trans h
  let top := fun (U : Finset F) (i : Fin (u-m-3)) => (V U).coeff (m+3+i.val)
  let key := fun U => (top U, (V U).eval 1, (V U).eval (-1))
  let labels := Fintype.piFinset (fun _ : Fin (u-m-3) => G) ×ˢ
    (nthRootsFinset e ((-b)^u) ×ˢ nthRootsFinset e (b^u))
  have hlabels : labels.card ≤ p^(u-m-3)*(e*e) := by
    unfold labels
    rw [Finset.card_product,Finset.card_product,Fintype.card_piFinset,Finset.prod_const,
        Finset.card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hg _)
      (Nat.mul_le_mul (bound_roots _ _) (bound_roots _ _))
  have hsgn (y) (hy : y ∈ E) : (frobenius F p) y = y ∧
      (1-y)^e = -b ∧ (-1-y)^e = b := by
    obtain ⟨v,hv,hn,hy',h₁,h₂⟩ := he y hy
    exact sign_half hpe h2 v y hv hn hy' h₁ h₂
  have hk (U) (hU : U ∈ E.powersetCard u) : key U ∈ labels := by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hU
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_,Finset.mem_product.mpr ⟨?_,?_⟩⟩
    · intro i
      change top U i ∈ (X^p-X : F[X]).roots.toFinset
      rw [Multiset.mem_toFinset,mem_roots (X_pow_sub_X_ne_zero hp),
        IsRoot.def,eval_sub,eval_pow,eval_X,sub_eq_zero]
      exact fixed_coeff (p := p) U (fun y hy => (hsgn y (hs hy)).1) _
    · apply (mem_nthRootsFinset hepos _).mpr
      exact (product_sign U 1 (-b) (fun y hy => (hsgn y (hs hy)).2.1)).trans (by rw [hc])
    · apply (mem_nthRootsFinset hepos _).mpr
      exact (product_sign U (-1) b (fun y hy => (hsgn y (hs hy)).2.2)).trans (by rw [hc])
  have hh : (L-1)*labels.card < (E.powersetCard u).card := by
    rw [Finset.card_powersetCard]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hlabels) hnum
  obtain ⟨A,hA,ha,hkey⟩ := large_fiber (E.powersetCard u) labels key hk hh
  obtain ⟨U₀,h₀⟩ := Finset.card_pos.mp (hL.trans_eq ha.symm)
  have hmem (U) (hU : U ∈ A) : U ⊆ E ∧ U.card = u := Finset.mem_powersetCard.mp (hA hU)
  let R := (X-C (1:F))*(X-C (-1:F))
  have hR : R.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
  have hrd : R.natDegree = 2 := by
    unfold R
    rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
      natDegree_X_sub_C,natDegree_X_sub_C]
  let P := fun U => (V U₀ - V U) /ₘ R
  have hprod (U) (hU : U ∈ A) : R * P U = V U₀ - V U := by
    have h₁ : (V U₀).eval 1 = (V U).eval 1 :=
      congrArg (fun w => w.2.1) (hkey U₀ h₀ U hU)
    have h₂ : (V U₀).eval (-1) = (V U).eval (-1) :=
      congrArg (fun w => w.2.2) (hkey U₀ h₀ U hU)
    have hdiv : R ∣ V U₀ - V U := two_roots h2 (by rw [eval_sub,h₁,sub_self])
      (by rw [eval_sub,h₂,sub_self])
    obtain ⟨Q,hQ⟩ := hdiv
    unfold P
    rw [hQ,mul_divByMonic_cancel_left _ hR]
  refine ⟨A,P,fun y => (V U₀).eval y / R.eval y,ha,?_,?_⟩
  · intro U hU W hW h
    have hv : V U = V W := sub_right_injective
      ((hprod U hU).symm.trans (by rw [h,hprod W hW]))
    ext x
    rw [← evalV,← evalV,hv]
  intro U hU
  refine ⟨?_,(hmem U hU).1,(hmem U hU).2,?_⟩
  · have ht : top U₀ = top U := congrArg Prod.fst (hkey U₀ h₀ U hU)
    have hd := upper_deg (m := m) U₀ U (hmem _ h₀).2 (hmem _ hU).2 (congrFun ht)
    unfold P
    rw [natDegree_divByMonic _ hR,hrd]
    omega
  intro y hy
  obtain ⟨_,_,_,_,h₁,h₂⟩ := he y ((hmem U hU).1 hy)
  have hn : R.eval y ≠ 0 := by
    unfold R
    rw [eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C]
    exact mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂)
  apply (eq_div_iff hn).mpr
  have h := congrArg (fun q : F[X] => q.eval y) (hprod U hU)
  rw [mul_comm]
  simpa only [eval_mul,eval_sub,(evalV U y).mpr hy,sub_zero] using h

end MCA.Fold
#print axioms MCA.Fold.folded_list
