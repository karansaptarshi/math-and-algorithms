import OrbitCount
import FieldFibers
import InterleavedLists
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# A partial fiber for interleaved lists

Take a product-class family in the quotient. One omitted fiber provides
common roots. On a second omitted fiber, partition the points into groups
that each offer a different symbol. This gives extra agreements even
when fixing the entire second fiber would cost too many list members.
-/
namespace MCA.Orbit
open Polynomial

variable {K F : Type*} [Field K] [Field F] [DecidableEq K] [DecidableEq F]

omit [Field K] in
/-- Some point is omitted by many supports. -/
theorem pick_spare (A : Finset (Finset K)) (E : Finset K) (u M : ℕ)
    (ha : ∀ U ∈ A, U ⊆ E ∧ U.card = u)
    (hc : E.card * M < A.card * (E.card-u)) :
    ∃ b ∈ E, M < (A.filter fun U => b ∉ U).card := by
  by_contra! h
  apply hc.not_ge
  calc
    _ = ∑ _U ∈ A, (E.card-u) := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ U ∈ A, ∑ b ∈ E, if b ∉ U then 1 else (0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro U hU
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_notMem_eq_sdiff,
        Finset.card_sdiff_of_subset (ha U hU).1, (ha U hU).2]
    _ = ∑ b ∈ E, (A.filter fun U => b ∉ U).card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_boole, Nat.cast_id]
    _ ≤ ∑ _b ∈ E, M := Finset.sum_le_sum h
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

omit [Field F] [DecidableEq K] in
/-- Encode each response by two indices. Pigeonholing the first leaves
a family whose second indices can all be offered on the same fiber. -/
theorem assign_spare [Fintype K] (T : Finset F) (A : Finset (Finset K))
    (value : Finset K → K) (B N t r : ℕ)
    (hn : Fintype.card K ≤ N*t) (ht : t*r ≤ T.card) (ha : N*B < A.card) :
    ∃ (A' : Finset (Finset K)) (ans : F → K), A' ⊆ A ∧ B < A'.card ∧
      ∀ U ∈ A', ∃ H ⊆ T, H.card = r ∧ ∀ x ∈ H, ans x = value U := by
  classical
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card K ≤ Fintype.card (Fin N × Fin t) by simpa using hn)
  obtain ⟨pos⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin t × Fin r) ≤ Fintype.card T by simpa using ht)
  let code := fun U => (enc (value U)).1
  have hex : ∃ i : Fin N, B < (A.filter fun U => code U = i).card := by
    by_contra! h
    apply ha.not_ge
    have hm : Set.MapsTo code (↑A : Set (Finset K))
        (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)) := fun _ _ => Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise hm]
    apply le_trans (Finset.sum_le_sum (g := fun _ => B) fun i _ => h i)
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
  obtain ⟨i, hi⟩ := hex
  let f := fun a => (pos a).val
  have hfi : Function.Injective f := Subtype.val_injective.comp pos.injective
  let g := fun a : Fin t × Fin r => Function.invFun enc (i, a.1)
  let ans := Function.extend f g (fun _ => 0)
  refine ⟨_, ans, Finset.filter_subset _ _, hi, ?_⟩
  intro U hu
  let idx := fun j : Fin r => ((enc (value U)).2, j)
  have hinj : Function.Injective idx := fun _ _ h => congrArg Prod.snd h
  refine ⟨Finset.univ.image (fun j => f (idx j)), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact (pos (idx j)).property
  · rw [Finset.card_image_of_injective _ (show Function.Injective (fun j => f (idx j)) from hfi.comp hinj),
      Finset.card_univ, Fintype.card_fin]
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    change Function.extend f g _ (f (idx j)) = _
    rw [hfi.extend_apply]
    have hu' : (enc (value U)).1 = i := (Finset.mem_filter.mp hu).2
    change Function.invFun enc (i, (enc (value U)).2) = value U
    rw [← hu', Prod.mk.eta]
    exact Function.leftInverse_invFun enc.injective (value U)

omit [DecidableEq K] [DecidableEq F] in
theorem inject_lift (ι : K →+* F) (B : F[X]) (hB : B ≠ 0) (h : ℕ) (hh : 0 < h) :
    Function.Injective (fun P : K[X] => B * (P.map ι).comp (X^h)) := by
  intro P Q heq
  have hp := mul_left_cancel₀ hB heq
  have hz : (P.map ι - Q.map ι).comp (X^h) = 0 := by rw [sub_comp, hp, sub_self]
  apply Polynomial.map_injective ι ι.injective
  apply sub_eq_zero.mp
  apply (comp_eq_zero_iff.mp hz).resolve_right
  intro hbad
  have he := congrArg natDegree hbad.2
  rw [natDegree_X_pow, natDegree_C] at he
  omega

/-- Lift a quotient list while matching an additional r positions in the
special fiber b. The chosen r positions can depend on the list member. -/
theorem extra_lift (ι : K →+* F) {h m u B r : ℕ} (D : Finset F) (E : Finset K)
    (hh : 0 < h) (hm : 0 < m) (h1 : (1:K) ∈ E)
    (hf : ∀ y ∈ E, (D.filter fun x => x^h = ι y).card = h)
    (b : K) (hb : b ≠ 1) (A : Finset (Finset K))
    (P : Finset K → K[X]) (C₀ : K[X]) (ans : F → K)
    (hc : B < A.card) (hinj : Set.InjOn P ↑A)
    (hP : ∀ U ∈ A, U ⊆ E.erase 1 ∧ U.card = u ∧ (P U).natDegree ≤ m-1 ∧
        ∀ y ∈ U, (P U).eval y = C₀.eval y / y)
    (hsp : ∀ U ∈ A, b ∉ U ∧ ∃ H ⊆ (D.filter fun x => x^h = ι b),
        H.card = r ∧ ∀ x ∈ H, ans x = (P U).eval b)
    (j : ℕ) (hj : 0 < j) :
    ¬ ListWithin j (m*h) (D.card - ((u+1)*h-1+r)) D B := by
  classical
  let fiber := fun y : K => D.filter (fun x => x^h = ι y)
  have hfd (y : K) : fiber y ⊆ D := Finset.filter_subset _ _
  have hfc (y : K) (hy : y ∈ E) : (fiber y).card = h := hf y hy
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq
    (show h-1 ≤ (fiber 1).card by rw [hfc _ h1]; omega)
  let R : F[X] := ∏ x ∈ T, (X - C x)
  have hRn : R ≠ 0 := (monic_prod_X_sub_C (fun x => x) T).ne_zero
  have hRd : R.natDegree = h-1 :=
    (natDegree_finsetProd_X_sub_C_eq_card T (fun x => x)).trans hTc
  have hRt (x : F) (hx : x ∈ T) : R.eval x = 0 := by
    simp [R, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, hx]
  let w := fun x : F => if x^h = ι b then ι (ans x) else (C₀.map ι).eval (x^h) / x^h
  let msg : Finset K → Fin j → F[X] := fun U _ => R * ((P U).map ι).comp (X^h)
  have him : Set.InjOn msg ↑A := by
    intro U hu V hv heq
    exact hinj hu hv (inject_lift ι R hRn h hh (congrFun heq ⟨0, hj⟩))
  intro hw
  apply hc.not_ge
  rw [← Finset.card_image_of_injOn him]
  apply hw (fun x _ => R.eval x * w x)
  intro Q hQ
  obtain ⟨U, hu, rfl⟩ := Finset.mem_image.mp hQ
  obtain ⟨hU, hUc, hd, hPe⟩ := hP U hu
  obtain ⟨hbU, H, hH, hHc, hHe⟩ := hsp U hu
  let S := U.biUnion fiber
  have hs (x : F) (hx : x ∈ S) : ∃ y ∈ U, x^h = ι y := by
    obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.mp hx
    exact ⟨y, hy, (Finset.mem_filter.mp hxy).2⟩
  have hdist : (↑U : Set K).PairwiseDisjoint fiber := by
    intro a _ c _ hac
    apply Finset.disjoint_left.mpr
    intro x hxa hxc
    exact hac (ι.injective ((Finset.mem_filter.mp hxa).2.symm.trans
      (Finset.mem_filter.mp hxc).2))
  have hSc : S.card = u*h := by
    calc
      _ = ∑ y ∈ U, (fiber y).card := Finset.card_biUnion hdist
      _ = ∑ _y ∈ U, h := Finset.sum_congr rfl (fun y hy =>
        hfc y (Finset.mem_erase.mp (hU hy)).2)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, hUc]
  have hST : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro x hxS hxT
    obtain ⟨y, hy, hxy⟩ := hs x hxS
    exact (Finset.mem_erase.mp (hU hy)).1
      (ι.injective (hxy.symm.trans (Finset.mem_filter.mp (hT hxT)).2))
  have hSTH : Disjoint (S ∪ T) H := by
    apply Finset.disjoint_left.mpr
    intro x hx hxH
    have hxb := (Finset.mem_filter.mp (hH hxH)).2
    rcases Finset.mem_union.mp hx with hxS | hxT
    · obtain ⟨y, hy, hxy⟩ := hs x hxS
      exact hbU ((ι.injective (hxy.symm.trans hxb)) ▸ hy)
    · exact hb (ι.injective (hxb.symm.trans (Finset.mem_filter.mp (hT hxT)).2))
  have hcard : (S ∪ T ∪ H).card = (u+1)*h-1+r := by
    rw [Finset.card_union_of_disjoint hSTH, Finset.card_union_of_disjoint hST,
      hSc, hTc, hHc, Nat.add_mul, one_mul]
    omega
  refine ⟨?_, S ∪ T ∪ H, ?_, by omega, ?_⟩
  · intro i
    have hd' : ((P U).map ι).natDegree ≤ m-1 := natDegree_map_le.trans hd
    have hmul := Nat.mul_le_mul_right h (show ((P U).map ι).natDegree + 1 ≤ m by omega)
    rw [Nat.add_mul, one_mul] at hmul
    change (R * ((P U).map ι).comp (X^h)).natDegree < m*h
    apply lt_of_le_of_lt natDegree_mul_le
    rw [hRd, natDegree_comp, natDegree_X_pow]
    omega
  · have hSD : S ⊆ D := Finset.biUnion_subset.mpr (fun y _ => hfd y)
    exact Finset.union_subset (Finset.union_subset hSD (hT.trans (hfd 1))) (hH.trans (hfd b))
  · intro x hx i
    change R.eval x * w x = (R * ((P U).map ι).comp (X^h)).eval x
    rw [eval_mul, eval_comp, eval_pow, eval_X]
    rcases Finset.mem_union.mp hx with hx | hxH
    · rcases Finset.mem_union.mp hx with hxS | hxT
      · obtain ⟨y, hy, hxy⟩ := hs x hxS
        have hne : x^h ≠ ι b := fun h => hbU ((ι.injective (hxy.symm.trans h)) ▸ hy)
        dsimp [w]
        rw [ite_eq_right hne, hxy, eval_map_apply, eval_map_apply, hPe y hy, map_div₀]
      · rw [hRt x hxT, zero_mul, zero_mul]
    · have hxb := (Finset.mem_filter.mp (hH hxH)).2
      dsimp [w]
      rw [ite_eq_left hxb, hHe x hxH, hxb, eval_map_apply]

/-- A numerical criterion for a partial-fiber list. N indexes palette
groups and t bounds the size of each group. The second fiber can hold
r copies of every symbol in one group. -/
theorem partial_list [Fintype K] (ι : K →+* F) {s u m h L B N t r : ℕ}
    (hs : 0 < s) (hh : 0 < h) (hm : 0 < m)
    (hd : (nthRootsFinset (s*h) (1:F)).card = s*h)
    (he : (nthRootsFinset s (1:K)).card = s)
    (hL : 0 < L) (hnum : (L-1)*(Fintype.card K^(u-(m-1)-2)*s) < (s-1).choose u)
    (hmean : (s-1)*(N*B) < L*(s-1-u))
    (hn : Fintype.card K ≤ N*t) (ht : t*r ≤ h) (j : ℕ) (hj : 0 < j) :
    ¬ ListWithin j (m*h) (s*h - ((u+1)*h-1+r)) (nthRootsFinset (s*h) (1:F)) B := by
  let D := nthRootsFinset (s*h) (1:F)
  let E := nthRootsFinset s (1:K)
  have h1 : (1:K) ∈ E := (mem_nthRootsFinset hs _).mpr (one_pow s)
  have hE : E.card = s := he
  have hD : D.card = s*h := hd
  obtain ⟨_, hf, _⟩ := field_fibers ι hs hh D E rfl rfl hd he
  have hfc (y : K) (hy : y ∈ E) := hf (ι y) (Finset.mem_image_of_mem ι hy)
  obtain ⟨A, P, C₀, hA, hinj, hP⟩ :=
    quotient_list E (u := u) (m := m-1) hs rfl he hL hnum
  obtain ⟨b, hb, hlarge⟩ := pick_spare A (E.erase 1) u (N*B)
    (fun U hu => ⟨(hP U hu).1, (hP U hu).2.1⟩)
    (by rw [Finset.card_erase_of_mem h1, hE, hA]; exact hmean)
  obtain ⟨hb1, hbE⟩ := Finset.mem_erase.mp hb
  obtain ⟨A', ans, hsub, hc, hres⟩ := assign_spare
    (D.filter fun x => x^h = ι b) (A.filter fun U => b ∉ U) (fun U => (P U).eval b)
    B N t r hn (by rw [hfc b hbE]; exact ht) hlarge
  have ha' : A' ⊆ A := hsub.trans (Finset.filter_subset _ _)
  have hfinal := extra_lift ι D E hh hm h1 hfc b hb1 A' P C₀ ans hc
    (fun _ hu _ hv h => hinj (ha' hu) (ha' hv) h)
    (fun U hu => hP U (ha' hu))
    (fun U hu => ⟨(Finset.mem_filter.mp (hsub hu)).2, hres U hu⟩) j hj
  rw [hD] at hfinal
  exact hfinal

local notation "pGL" => (18446744069414584321 : ℕ)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem gold_prime : Nat.Prime pGL := by
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2,3,5,17,257,65537] },
    .lucas { root := 3, primeFactors := [2] }])

local instance : Fact (Nat.Prime pGL) := ⟨gold_prime⟩

local notation "GFGL" => GaloisField pGL 3
noncomputable local instance : Fintype GFGL := Fintype.ofFinite _

theorem gold_card : Fintype.card GFGL = pGL^3 := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card pGL 3 (by decide)

/-- At length 2^20 this reaches the closed ball at agreement 1/2+1/64. -/
theorem gold20 (j : ℕ) (hj : 0 < j) :
    let D := nthRootsFinset 1048576 (1:GFGL)
    D.card = 1048576 ∧
      ¬ ListWithin j 524288 507904 D (Fintype.card GFGL / 2^128) := by
  classical
  intro D
  let ι : ZMod pGL →+* GFGL := ZMod.castHom (dvd_refl pGL) GFGL
  have he : (nthRootsFinset 128 (1 : ZMod pGL)).card = 128 := by
    apply subgroup_size (a := (pGL-1)/128) (by decide)
    rw [ZMod.card]
  have hd : D.card = 1048576 := by
    apply subgroup_size (a := (pGL^3-1)/1048576) (by decide)
    rw [gold_card]
    decide
  refine ⟨hd, ?_⟩
  rw [gold_card]
  refine partial_list ι (s := 128) (u := 65) (m := 64) (h := 8192)
    (L := 90680420711626756043662381605286945) (N := 2251799813160961)
    (t := 8192) (r := 1) (B := pGL^3/2^128) (by decide) (by decide)
    (by decide) hd he (by decide) ?_ (by decide) ?_ (by decide) j hj
  · rw [ZMod.card, Nat.choose_eq_fast_choose]
    decide
  · rw [ZMod.card]
    decide

/-- At the full Goldilocks power-of-two length, get 4365 extra agreements. -/
theorem gold32 (j : ℕ) (hj : 0 < j) :
    let D := nthRootsFinset 4294967296 (1:GFGL)
    D.card = 4294967296 ∧
      ¬ ListWithin j 2147483648 2080370420 D (Fintype.card GFGL / 2^128) := by
  classical
  intro D
  let ι : ZMod pGL →+* GFGL := ZMod.castHom (dvd_refl pGL) GFGL
  have he : (nthRootsFinset 128 (1 : ZMod pGL)).card = 128 := by
    apply subgroup_size (a := (pGL-1)/128) (by decide)
    rw [ZMod.card]
  have hd : D.card = 4294967296 := by
    apply subgroup_size (a := (pGL^3-1)/4294967296) (by decide)
    rw [gold_card]
    decide
  refine ⟨hd, ?_⟩
  rw [gold_card]
  refine partial_list ι (s := 128) (u := 65) (m := 64) (h := 33554432)
    (L := 90680420711626756043662381605286945) (N := 2399732544479587)
    (t := 7687) (r := 4365) (B := pGL^3/2^128) (by decide) (by decide)
    (by decide) hd he (by decide) ?_ (by decide) ?_ (by decide) j hj
  · rw [ZMod.card, Nat.choose_eq_fast_choose]
    decide
  · rw [ZMod.card]
    decide

end MCA.Orbit

#print axioms MCA.Orbit.partial_list
#print axioms MCA.Orbit.gold20
#print axioms MCA.Orbit.gold32
