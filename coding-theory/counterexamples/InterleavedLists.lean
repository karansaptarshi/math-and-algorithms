import ReedSolomonMCA

/-!
# Interleaved list thresholds at and near capacity
AI-authored private research draft, 12 December 2026.
Uses the elementary packing and iterated Schönheim bounds.
Main theorems are MCA.list_iff, MCA.list_edge and MCA.list_at_capacity.
-/

section ListBaseProof
/-!
# Interleaved Reed–Solomon lists

A message consists of m polynomials of degree below k. List members
must match the received columns simultaneously on the same coordinates.
For n ≥ k, evaluation identifies distinct valid messages with distinct
codewords. We present upper bounds on all finite lists and explicit
attaining or violating lists.
-/
namespace MCA
open Polynomial

variable {F : Type*} [Field F] {m : ℕ}

def Member (k s : ℕ) (D : Finset F) (w : F → Fin m → F)
    (P : Fin m → F[X]) : Prop :=
  (∀ i, (P i).natDegree < k) ∧ ∃ S : Finset F, S ⊆ D ∧ D.card - s ≤ S.card ∧
    ∀ x ∈ S, ∀ i, w x i = (P i).eval x

def ListWithin (m k s : ℕ) (D : Finset F) (B : ℕ) : Prop :=
  ∀ (w : F → Fin m → F) (L : Finset (Fin m → F[X])),
    (∀ P ∈ L, Member k s D w P) → L.card ≤ B

theorem Member.mono {k s t : ℕ} {D : Finset F} {w : F → Fin m → F}
    {P : Fin m → F[X]} (hp : Member k s D w P) (hst : s ≤ t) : Member k t D w P := by
  obtain ⟨hd,S,hD,hc,hev⟩ := hp
  exact ⟨hd,S,hD,by omega,hev⟩

end MCA
end ListBaseProof

section ListPackingProof
/-!
# Packing bounds for interleaved Reed–Solomon lists

Two different messages cannot both agree with the received word on the
same k coordinates. Counting all such k-subsets gives the packing bound.
Extending one coordinate at a time and rounding down after each step
gives the nested Schönheim bound.
-/

namespace MCA

open Polynomial

/-- Work back from k fixed coordinates. At depth t there are k − t
coordinates already fixed. -/
def listRec (n a k : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => (n - (k - (t+1))) * listRec n a k t / (a - (k - (t+1)))

/-- A pointwise bound for a packing. The sets indexed by L contain J,
have size at least a, and each k-set is in at most one of them.
This version applies to arbitrary finite families of subsets. -/
theorem list_nested_at {α ι : Type*} {k a t : ℕ} (D : Finset α)
    (S : ι → Finset α) (L : Finset ι) (J : Finset α)
    (ha : k ≤ a) (hJ : J ⊆ D) (ht : J.card + t = k)
    (hS : ∀ P ∈ L, S P ⊆ D ∧ a ≤ (S P).card ∧ J ⊆ S P)
    (hsep : ∀ P ∈ L, ∀ Q ∈ L, ∀ U : Finset α,
      U ⊆ S P → U ⊆ S Q → U.card = k → P = Q) :
    L.card ≤ listRec D.card a k t := by
  classical
  induction t generalizing L J with
  | zero =>
    rw [listRec]
    apply Finset.card_le_one.mpr
    intro P hP Q hQ
    exact hsep P hP Q hQ J (hS P hP).2.2 (hS Q hQ).2.2 (by omega)
  | succ t ih =>
    rw [listRec, show k - (t+1) = J.card by omega]
    apply (Nat.le_div_iff_mul_le (by omega : 0 < a - J.card)).mpr
    calc
      _ = ∑ _P ∈ L, (a - J.card) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ P ∈ L, ∑ x ∈ D \ J, if x ∈ S P then 1 else (0 : ℕ) := by
        apply Finset.sum_le_sum
        intro P hP
        obtain ⟨hPD, hsize, hJP⟩ := hS P hP
        rw [Finset.sum_boole, Nat.cast_id]
        apply le_trans (Nat.sub_le_sub_right hsize J.card)
        rw [← Finset.card_sdiff_of_subset hJP]
        apply Finset.card_le_card
        intro x hx
        obtain ⟨hxP, hxJ⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hPD hxP, hxJ⟩, hxP⟩
      _ ≤ ∑ _x ∈ D \ J, listRec D.card a k t := by
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨hxD, hxJ⟩ := Finset.mem_sdiff.mp hx
        rw [Finset.sum_boole, Nat.cast_id]
        refine ih _ (insert x J) (Finset.insert_subset hxD hJ) ?_ ?_ ?_
        · rw [Finset.card_insert_of_notMem hxJ]
          omega
        · intro P hP
          obtain ⟨hPL, hxP⟩ := Finset.mem_filter.mp hP
          obtain ⟨hPD, hsize, hJP⟩ := hS P hPL
          exact ⟨hPD, hsize, Finset.insert_subset hxP hJP⟩
        · intro P hP Q hQ
          exact hsep P (Finset.mem_filter.mp hP).1 Q (Finset.mem_filter.mp hQ).1
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hJ]

variable {F : Type*} [Field F]

/-- The full agreement sets give a packing. The same k points determine
every component polynomial, regardless of the interleaving order. -/
private theorem list_sets {m k s a : ℕ} {D : Finset F} {w : F → Fin m → F}
    {L : Finset (Fin m → F[X])} (hka : 0 < k ∧ k ≤ a) (hs : a + s ≤ D.card)
    (hL : ∀ P ∈ L, Member k s D w P) :
    ∃ S : (Fin m → F[X]) → Finset F, (∀ P ∈ L, S P ⊆ D ∧ a ≤ (S P).card) ∧
      ∀ P ∈ L, ∀ Q ∈ L, ∀ U : Finset F, U ⊆ S P → U ⊆ S Q → U.card = k → P = Q := by
  classical
  let S := fun P : Fin m → F[X] => D.filter (fun x => ∀ i, w x i = (P i).eval x)
  refine ⟨S, ?_, ?_⟩
  · intro P hP
    obtain ⟨_, U, hUD, hsize, heval⟩ := hL P hP
    refine ⟨Finset.filter_subset _ _, le_trans (show a ≤ U.card by omega) ?_⟩
    exact Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨hUD hx, heval x hx⟩)
  · intro P hP Q hQ U hUP hUQ hcard
    funext i
    apply eq_of_natDegree_lt_card_of_eval_eq' (P i) (Q i) U
    · intro x hx
      exact ((Finset.mem_filter.mp (hUP hx)).2 i).symm.trans
        ((Finset.mem_filter.mp (hUQ hx)).2 i)
    · rw [hcard]
      exact max_lt ((hL P hP).1 i) ((hL Q hQ).1 i)

/-- Counting all k-sets without replacement. -/
theorem list_packing (m k s a : ℕ) (D : Finset F) (hk : 0 < k)
    (ha : k ≤ a) (hs : a+s ≤ D.card) :
    ListWithin m k s D (D.card.choose k / a.choose k) := by
  classical
  intro w L hL
  obtain ⟨S, hS, hsep⟩ := list_sets ⟨hk,ha⟩ hs hL
  let T := fun P => (S P).powersetCard k
  have hdis : (↑L : Set (Fin m → F[X])).PairwiseDisjoint T := by
    intro P hP Q hQ hne
    apply Finset.disjoint_left.mpr
    intro U hUP hUQ
    obtain ⟨hu, hc⟩ := Finset.mem_powersetCard.mp hUP
    exact hne (hsep P hP Q hQ U hu (Finset.mem_powersetCard.mp hUQ).1 hc)
  apply (Nat.le_div_iff_mul_le (Nat.choose_pos ha)).mpr
  calc
    _ = ∑ _P ∈ L, a.choose k := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ P ∈ L, (T P).card := by
      apply Finset.sum_le_sum
      intro P hP
      rw [show T P = (S P).powersetCard k from rfl, Finset.card_powersetCard]
      exact Nat.choose_le_choose k (hS P hP).2
    _ = (L.biUnion T).card := (Finset.card_biUnion hdis).symm
    _ ≤ (D.powersetCard k).card := Finset.card_le_card
      (Finset.biUnion_subset.mpr (fun P hP => Finset.powersetCard_mono (hS P hP).1))
    _ = _ := Finset.card_powersetCard _ _

/-- The iterated bound rounds down at each extension step. -/
theorem list_nested (m k s a : ℕ) (D : Finset F) (hk : 0 < k)
    (ha : k ≤ a) (hs : a+s ≤ D.card) :
    ListWithin m k s D (listRec D.card a k k) := by
  intro w L hL
  obtain ⟨S, hS, hsep⟩ := list_sets ⟨hk,ha⟩ hs hL
  refine list_nested_at D S L ∅ ha (Finset.empty_subset _) (by simp) ?_ hsep
  intro P hP
  exact ⟨(hS P hP).1, (hS P hP).2, Finset.empty_subset _⟩

end MCA
end ListPackingProof

section ListLowerProof
/-!
# Large interleaved lists at and beyond capacity

When k agreements suffice, each k-subset can be the exact agreement
set of a distinct message against the same received word. When k-1
agreements suffice, a single fixed set works for an entire family of
messages parametrized by one field element per component.
-/

namespace MCA
open Polynomial

variable {F : Type*} [Field F]

/-- Repeat X^k across the received components. Subtracting the monic
vanishing polynomial of any k-set produces a valid message agreeing
exactly on that set. -/
theorem list_lower (m k s B : ℕ) (D : Finset F) (hm : 0 < m) (hk : 0 < k)
    (hs : D.card ≤ k+s) (hB : B < D.card.choose k) : ¬ ListWithin m k s D B := by
  classical
  let L : Finset F → F[X] := fun U => ∏ x ∈ U, (X - C x)
  have hroot (U : Finset F) (x : F) : (L U).eval x = 0 ↔ x ∈ U := by
    simp [L, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  have hdeg (U : Finset F) (hc : U.card = k) : (X^k - L U).natDegree < k := by
    by_cases hzero : X^k - L U = 0
    · simpa [hzero] using hk
    have hL : (L U).Monic := monic_prod_X_sub_C (fun x => x) U
    have hLn : (L U).natDegree = U.card :=
      natDegree_finsetProd_X_sub_C_eq_card U (fun x => x)
    have hX : (X^k : F[X]).Monic := monic_X_pow k
    have he : (X^k : F[X]).degree = (L U).degree := by
      rw [degree_X_pow, degree_eq_natDegree hL.ne_zero, hLn, hc]
    apply (natDegree_lt_iff_degree_lt hzero).mpr
    exact (degree_sub_lt_left he hX.ne_zero
      (hX.leadingCoeff.trans hL.leadingCoeff.symm)).trans_eq (degree_X_pow k)
  let P : Finset F → Fin m → F[X] := fun U _ => X^k - L U
  have hinj : Function.Injective P := by
    intro U V h
    have he : L U = L V := sub_right_inj.mp (congrFun h ⟨0, hm⟩)
    ext x
    rw [← hroot U x, ← hroot V x, he]
  intro hw
  have hc := hw (fun x _ => x^k) ((D.powersetCard k).image P) (by
    intro Q hQ
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨hUD, hUk⟩ := Finset.mem_powersetCard.mp hU
    refine ⟨fun _ => hdeg U hUk, U, hUD, by omega, ?_⟩
    intro x hx i
    change x^k = (X^k - L U).eval x
    rw [eval_sub, eval_pow, eval_X, (hroot U x).mpr hx, sub_zero])
  rw [Finset.card_image_of_injective _ hinj, Finset.card_powersetCard] at hc
  exact hB.not_ge hc

/-- Independent multiples of a fixed locator give |F|^m messages,
all agreeing with the zero word on a fixed set of k-1 positions. -/
theorem list_free_power [Fintype F] (m k s B : ℕ) (D : Finset F)
    (hk : 0 < k) (hn : k ≤ D.card) (hs : D.card < k+s)
    (hB : B < Fintype.card F ^ m) : ¬ ListWithin m k s D B := by
  classical
  obtain ⟨U, hUD, hc⟩ := Finset.exists_subset_card_eq (show k - 1 ≤ D.card by omega)
  let L : F[X] := ∏ x ∈ U, (X - C x)
  have hL : L.Monic := monic_prod_X_sub_C (fun x => x) U
  have hdeg : L.natDegree = U.card := natDegree_finsetProd_X_sub_C_eq_card U (fun x => x)
  have hroot (x : F) : L.eval x = 0 ↔ x ∈ U := by
    simp [L, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  let P : (Fin m → F) → Fin m → F[X] := fun a i => C (a i) * L
  have hinj : Function.Injective P := by
    intro a b h
    funext i
    exact C_injective (mul_right_cancel₀ hL.ne_zero (congrFun h i))
  intro hw
  have hcard := hw (fun _ _ => 0) (Finset.univ.image P) (by
    intro Q hQ
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hQ
    refine ⟨fun i => lt_of_le_of_lt (natDegree_C_mul_le (a i) L) (by omega),
      U, hUD, by omega, ?_⟩
    intro x hx i
    change (0 : F) = (C (a i) * L).eval x
    rw [eval_mul, (hroot x).mpr hx, mul_zero])
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin] at hcard
  exact hB.not_ge hcard

/-- In particular, fewer than |F| messages cannot bound this list for
any positive interleaving depth. -/
theorem list_free [Fintype F] (m k s B : ℕ) (D : Finset F)
    (hm : 0 < m) (hk : 0 < k) (hn : k ≤ D.card) (hs : D.card < k+s)
    (hB : B < Fintype.card F) : ¬ ListWithin m k s D B := by
  apply list_free_power m k s B D hk hn hs
  exact hB.trans_le (Nat.le_self_pow (by omega) _)

end MCA
end ListLowerProof

section ListTargetProof
namespace MCA
open Polynomial
variable {F : Type*} [Field F]

/-- Evaluation is injective on the list of interleaved messages. -/
theorem list_inj (m k s : ℕ) (D : Finset F) (hn : k ≤ D.card) (w : F → Fin m → F) :
    Function.Injective (fun P : {P // Member k s D w P} =>
      fun (x : D) (i : Fin m) => (P.val i).eval x.val) := by
  intro P Q he
  apply Subtype.ext
  funext i
  apply eq_of_natDegree_lt_card_of_eval_eq' (P.val i) (Q.val i) D
  · intro x hx
    exact congrFun (congrFun he ⟨x,hx⟩) i
  · have hp := P.property.1 i
    have hq := Q.property.1 i
    omega

variable [Fintype F]

def ListTarget (m k s : ℕ) (D : Finset F) : Prop :=
  ∀ w : F → Fin m → F, Nat.card {P // Member k s D w P} * 2^128 ≤ Fintype.card F

theorem list_iff (m k s : ℕ) (D : Finset F) (hn : k ≤ D.card) :
    ListTarget m k s D ↔ ListWithin m k s D (Fintype.card F / 2^128) := by
  classical
  have hf (w : F → Fin m → F) : Finite {P // Member k s D w P} :=
    Finite.of_injective _ (list_inj m k s D hn w)
  have pos : 0 < (2:ℕ)^128 := by decide
  constructor
  · intro h w L hL
    let _ := hf w
    let j : L → {P // Member k s D w P} := fun P => ⟨P.val,hL _ P.property⟩
    have hj : Function.Injective j := by
      intro P Q he
      have heq := congrArg Subtype.val he
      exact Subtype.ext heq
    have hh := Nat.card_le_card_of_injective j hj
    rw [Nat.card_eq_fintype_card (α := ↥L), Fintype.card_coe] at hh
    exact hh.trans ((Nat.le_div_iff_mul_le pos).mpr (h w))
  · intro h w
    let _ := hf w
    let _ := Fintype.ofFinite {P // Member k s D w P}
    apply (Nat.le_div_iff_mul_le pos).mp
    let L : Finset {P // Member k s D w P} := Finset.univ
    have hu := h w (L.image Subtype.val) (by
      intro P hP
      obtain ⟨Q,_,rfl⟩ := Finset.mem_image.mp hP
      exact Q.property)
    rw [Finset.card_image_iff.mpr Subtype.val_injective.injOn] at hu
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact hu

/-- Translation for any rational radius u/d using closed balls. -/
theorem grid_cut {Q : ℕ → Prop} {r : ℕ} (h : ∀ s : ℕ, Q s ↔ s ≤ r)
    (n u d : ℕ) (hd : 0 < d) :
    Q (n*u/d) ↔ n*u < (r+1)*d := by
  rw [h, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd]

end MCA
end ListTargetProof

section ListThresholdProof
namespace MCA
variable {F : Type*} [Field F] [Fintype F]

theorem list_edge (m k r : ℕ) (D : Finset F) (hm : 0 < m)
    (hk : 0 < k) (hD : D.card = k+1+r)
    (hu : listRec D.card (k+1) k k ≤ Fintype.card F / 2^128)
    (hl : Fintype.card F / 2^128 < D.card.choose k) (s : ℕ) :
    ListTarget m k s D ↔ s ≤ r := by
  rw [list_iff m k s D (by omega)]
  constructor
  · intro h
    by_contra hs
    exact list_lower m k s _ D hm hk (by omega) hl h
  · intro hs w L hL
    exact (list_nested m k s (k+1) D hk (by omega) (by omega) w L hL).trans hu

theorem list_at_capacity (m k r : ℕ) (D : Finset F) (hm : 0 < m)
    (hk : 0 < k) (hD : D.card = k+r)
    (hu : D.card.choose k ≤ Fintype.card F / 2^128) (s : ℕ) :
    ListTarget m k s D ↔ s ≤ r := by
  rw [list_iff m k s D (by omega)]
  constructor
  · intro h
    by_contra hs
    exact list_free m k s _ D hm hk (by omega) (by omega)
      (Nat.div_lt_self Fintype.card_pos (by decide)) h
  · intro hs w L hL
    have hh := list_packing m k s k D hk le_rfl (by omega) w L hL
    rw [Nat.choose_self,Nat.div_one] at hh
    exact hh.trans hu

end MCA
end ListThresholdProof

#print axioms MCA.list_packing
#print axioms MCA.list_nested
#print axioms MCA.list_lower
#print axioms MCA.list_free_power
#print axioms MCA.list_inj
#print axioms MCA.list_iff
#print axioms MCA.list_edge
#print axioms MCA.list_at_capacity
#print axioms MCA.grid_cut
