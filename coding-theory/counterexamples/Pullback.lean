import ReedSolomonMCA

/-!
# Lifting failure of joint agreement

Interpolation on the original agreement set detects arbitrary fits
upstairs. This allows missing points in the fibers, padding by common
zeros, and an interval of possible new dimensions.
-/

namespace MCA.Pullback
open Polynomial

variable {F : Type*} [Field F]

def Fits (k : ℕ) (w : F → F) (S : Finset F) : Prop :=
  ∃ p : F[X], p.natDegree < k ∧ ∀ y ∈ S, w y = p.eval y

private theorem descends {k K : ℕ} (φ B : F[X]) (w : F → F) (S V : Finset F)
    (hk : 0 < k)
    (hφ : 0 < φ.natDegree) (hn : B ≠ 0)
    (hK : K ≤ B.natDegree + k * φ.natDegree)
    (hv : B.natDegree + (S.card-1)*φ.natDegree < V.card)
    (hmap : ∀ x ∈ V, φ.eval x ∈ S ∨ B.eval x = 0)
    (hp : Fits K (fun x => B.eval x * w (φ.eval x)) V) : Fits k w S := by
  classical
  obtain ⟨p,hp,he⟩ := hp
  let R := Lagrange.interpolate S id w
  have hR (y : F) (hy : y ∈ S) : w y = R.eval y :=
    (Lagrange.eval_interpolate_at_node w (Set.injOn_id _) hy).symm
  refine ⟨R,?_,hR⟩
  by_cases hr : R = 0
  · simpa [hr] using hk
  have hd : R.natDegree < S.card :=
    (natDegree_lt_iff_degree_lt hr).mpr (Lagrange.degree_interpolate_lt w (Set.injOn_id _))
  by_contra h
  have hle : k*φ.natDegree ≤ R.natDegree*φ.natDegree := Nat.mul_le_mul_right _ (by omega)
  have hdeg : (B * R.comp φ).natDegree = B.natDegree + R.natDegree*φ.natDegree := by
    have hpos : 0 < (R.comp φ).natDegree := by
      rw [natDegree_comp]
      exact Nat.mul_pos (by omega) hφ
    rw [natDegree_mul hn (ne_zero_of_natDegree_gt hpos),natDegree_comp]
  have hmul : R.natDegree * φ.natDegree ≤ (S.card-1)*φ.natDegree :=
    Nat.mul_le_mul_right _ (by omega)
  have heq : p = B * R.comp φ := by
    apply eq_of_natDegree_lt_card_of_eval_eq' p _ V
    · intro x hx
      rw [eval_mul,eval_comp,← he x hx]
      rcases hmap _ hx with hy|hy
      · simp only [hR _ hy]
      · simp only [hy,zero_mul]
    · omega
  rw [heq,hdeg] at hp
  omega

/-- An exact relation for one support. The upper bound on K prevents
a high-degree interpolant from turning into a fit after composition. -/
theorem iff_fit {k K : ℕ} (φ B : F[X]) (w : F → F) (S V : Finset F)
    (hk : 0 < k)
    (hφ : 0 < φ.natDegree) (hn : B ≠ 0)
    (hl : B.natDegree + (k-1)*φ.natDegree < K)
    (hu : K ≤ B.natDegree + k * φ.natDegree)
    (hv : B.natDegree + (S.card-1)*φ.natDegree < V.card)
    (hmap : ∀ x ∈ V, φ.eval x ∈ S ∨ B.eval x = 0) :
    Fits K (fun x => B.eval x * w (φ.eval x)) V ↔ Fits k w S := by
  refine ⟨descends φ B w S V hk hφ hn hu hv hmap, ?_⟩
  rintro ⟨p,hp,he⟩
  refine ⟨B * p.comp φ,?_,?_⟩
  · apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_comp]
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hl
  · intro x hx
    rw [eval_mul,eval_comp]
    rcases hmap _ hx with hy|hy
    · simp only [he _ hy]
    · simp only [hy,zero_mul]

/-- The input support is allowed to depend on the slope. -/
theorem bad {k K a : ℕ} (φ B : F[X]) (f g : F → F) (D S V : Finset F)
    (hk : 0 < k)
    (hφ : 0 < φ.natDegree) (hn : B ≠ 0)
    (hl : B.natDegree + (k-1)*φ.natDegree < K)
    (hu : K ≤ B.natDegree + k * φ.natDegree)
    (hv : B.natDegree + (S.card-1)*φ.natDegree < V.card)
    (hmap : ∀ x ∈ V, φ.eval x ∈ S ∨ B.eval x = 0)
    (hD : V ⊆ D) (ha : a ≤ V.card) {z : F}
    (hfit : Fits k (fun y => f y + z*g y) S)
    (hnofit : ¬ (Fits k f S ∧ Fits k g S)) :
    Bad K (D.card-a) D (fun x => B.eval x * f (φ.eval x))
      (fun x => B.eval x * g (φ.eval x)) z := by
  refine ⟨V,hD,by omega,?_,?_⟩
  · obtain ⟨p,hp,he⟩ := (iff_fit φ B _ S V hk hφ hn hl hu hv hmap).mpr hfit
    refine ⟨p,hp,?_⟩
    intro x hx
    rw [← he _ hx]
    ring
  · rintro ⟨h1,h2⟩
    exact hnofit ⟨(iff_fit φ B f S V hk hφ hn hl hu hv hmap).mp h1,
      (iff_fit φ B g S V hk hφ hn hl hu hv hmap).mp h2⟩

/-- The common omitted label may be used for up to h-1 extra matches.
    It suffices to know the sizes of fibers over the selected labels. -/
theorem marked [DecidableEq F] {k h a : ℕ} (φ : F[X]) (D E Z : Finset F) (f g : F → F)
    (hk : 0 < k) (hh : 0 < h) (hd : φ.natDegree = h)
    (hf : ∀ y ∈ E, (D.filter fun x => φ.eval x = y).card = h)
    {d : F} (he : d ∈ E)
    (hw : ∀ z ∈ Z, ∃ S : Finset F, S ⊆ E.erase d ∧ S.card = a ∧
      Fits k (fun y => f y + z*g y) S ∧ ¬ (Fits k f S ∧ Fits k g S)) (ha : 0 < a) :
    ∃ f' g' : F → F, ∀ z ∈ Z, Bad (k*h) (D.card - ((a+1)*h-1)) D f' g' z := by
  let Fd := D.filter fun x => φ.eval x = d
  have hfc : Fd.card = h := hf d he
  obtain ⟨T,hT,ht⟩ := Finset.exists_subset_card_eq (show h-1 ≤ Fd.card by omega)
  let B : F[X] := ∏ u ∈ T, (X - C u)
  have hn : B ≠ 0 := (monic_prod_X_sub_C (fun u => u) T).ne_zero
  have hb : B.natDegree = h-1 := (natDegree_finsetProd_X_sub_C_eq_card T id).trans ht
  have hbt (x : F) (hx : x ∈ T) : B.eval x = 0 := by
    simp [B,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero,hx]
  refine ⟨fun x => B.eval x * f (φ.eval x),fun x => B.eval x * g (φ.eval x),?_⟩
  intro z hz
  obtain ⟨S,hS,hs,hfit,hnofit⟩ := hw z hz
  let U := D.filter fun x => φ.eval x ∈ S
  have hu : U.card = a*h := by
    unfold U
    rw [← Finset.sum_card_fiberwise_eq_card_filter D S (fun x => φ.eval x)]
    calc
      _ = ∑ _y ∈ S, h := Finset.sum_congr rfl
        (fun y hy => hf y (Finset.mem_erase.mp (hS hy)).2)
      _ = _ := by rw [Finset.sum_const,smul_eq_mul,hs]
  have hdis : Disjoint U T := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (Finset.mem_erase.mp (hS (Finset.mem_filter.mp hx).2)).1
      (Finset.mem_filter.mp (hT hx')).2
  have hv : (U ∪ T).card = a*h + (h-1) := by
    rw [Finset.card_union_of_disjoint hdis,hu,ht]
  have hm (x : F) (hx : x ∈ U ∪ T) : φ.eval x ∈ S ∨ B.eval x = 0 := by
    rcases Finset.mem_union.mp hx with hxu | hxt
    · exact Or.inl (Finset.mem_filter.mp hxu).2
    · exact Or.inr (hbt x hxt)
  have hD : U ∪ T ⊆ D := Finset.union_subset (Finset.filter_subset _ _)
    (hT.trans (Finset.filter_subset _ _))
  have hkm : (k-1)*h + h = k*h := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hk]
  have ham : (a-1)*h + h = a*h := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel ha]
  apply bad φ B f g D S (U ∪ T) hk (by omega) hn _ _ _ hm hD _ hfit hnofit
  · rw [hb,hd]; omega
  · rw [hb,hd]; omega
  · rw [hb,hd,hs]; omega
  · rw [Nat.add_mul,one_mul]; omega

end MCA.Pullback

#print axioms MCA.Pullback.iff_fit
#print axioms MCA.Pullback.bad
#print axioms MCA.Pullback.marked
