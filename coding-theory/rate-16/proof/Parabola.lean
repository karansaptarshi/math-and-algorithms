import Witness
import Mathlib.Data.Fintype.EquivFin

/-!
A lower bound with no graph-existence or geometric hypotheses.
Use m labels on the parabola (t,t²), and a spare label on leftover sites.
-/
namespace Interval
open Polynomial Finset
variable {F : Type} [Field F] [Fintype F]

omit [Field F] in
/-- A coloring with m level sets of equal prescribed size. -/
theorem blocks (D : Finset F) (m l : ℕ) (space : m*l ≤ D.card)
    (field : m+1 ≤ Fintype.card F) :
    ∃ (t : Fin m → F) (h : F → F) (S : Fin m → Finset F),
      Function.Injective t ∧ (∀ i, S i ⊆ D) ∧ (∀ i, (S i).card = l) ∧
      (∀ i y, y ∈ S i ↔ h y = t i) := by
  classical
  obtain ⟨p⟩ : Nonempty ((Fin m × Fin l) ↪ ↥D) :=
    Function.Embedding.nonempty_of_card_le (by simpa using space)
  obtain ⟨v⟩ : Nonempty (Fin (m+1) ↪ F) :=
    Function.Embedding.nonempty_of_card_le (by simpa using field)
  let x := fun j => (p j).val
  have hx : Function.Injective x := fun _ _ e => p.injective (Subtype.ext e)
  let t := fun i : Fin m => v i.castSucc
  have ht : Function.Injective t := v.injective.comp (Fin.castSucc_injective m)
  let h := Function.extend x (fun j => t j.1) (fun _ => v (Fin.last m))
  let S := fun i : Fin m => univ.image (fun a : Fin l => x (i,a))
  refine ⟨t,h,S,ht,?_,?_,?_⟩
  · intro i y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact (p (i,a)).property
  · intro i
    have inj : Function.Injective (fun a : Fin l => x (i,a)) :=
      fun _ _ e => congrArg Prod.snd (hx e)
    unfold S
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · intro i y
    constructor
    · intro hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      exact hx.extend_apply (fun j => t j.1) (fun _ => v (Fin.last m)) (i,a)
    · intro hy
      by_cases e : ∃ a, x a = y
      · obtain ⟨⟨j,b⟩,rfl⟩ := e
        have val : h (x (j,b)) = t j :=
          hx.extend_apply (fun u => t u.1) (fun _ => v (Fin.last m)) (j,b)
        have hi : j = i := ht (val.symm.trans hy)
        subst j
        exact mem_image.mpr ⟨b,mem_univ _,rfl⟩
      · unfold h at hy
        rw [Function.extend_apply' _ _ _ e] at hy
        exact False.elim (Fin.castSucc_ne_last i (v.injective hy.symm))

/-- Each of m disjoint classes of l sites provides |D|−l bad slopes.
The field may have arbitrary characteristic and D can be any set. -/
theorem parabolaAux (D : Finset F) (m k l : ℕ)
    (space : m*l ≤ D.card) (hk : 2 ≤ k) (hl : k ≤ l)
    (labels : m+1 ≤ Fintype.card F)
    (big : (m*(D.card-l)) * (m*(D.card-l)) < Fintype.card F) 
    (condition : (F → F) → (F → F) → Prop)
    (extra : ∀ (t : Fin m → F) (h : F → F) (S : Fin m → Finset F),
      Function.Injective t → (∀ i, S i ⊆ D) → (∀ i, (S i).card = l) →
      (∀ i y, y ∈ S i ↔ h y = t i) → ∀ s b : F,
      condition (fun y => h y ^ 2 + s*y*(h y + b*h y ^ 2)) (fun y => h y + b*h y ^ 2)) :
    ∃ f g : F → F, ∃ Z : Finset F, condition f g ∧ Z.card = m*(D.card-l) ∧
      ∀ z ∈ Z, Bad D k (l+1) f g z := by
  classical
  obtain ⟨t,h,S,ht,sub,len,eq⟩ := blocks D m l space labels
  let T (i : Fin m) := D \ S i
  have size (i : Fin m) : (T i).card = D.card-l := by
    unfold T
    rw [card_sdiff_of_subset (sub i),len]
  let e := fun i => (equivFinOfCardEq (size i)).symm
  let x := fun j : Fin m × Fin (D.card-l) => (e j.1 j.2).val
  have inside (i) : x i ∈ D ∧ x i ∉ S i.1 := mem_sdiff.mp (e i.1 i.2).property
  have miss (i) : t i.1 ≠ h (x i) := fun he => (inside i).2 ((eq i.1 _).mpr he.symm)
  have card : Fintype.card (Fin m × Fin (D.card-l)) = m*(D.card-l) := by simp
  rw [←card]
  apply witnessesAux D k (l+1) h (fun y => h y ^ 2) x (fun i => S i.1)
    (fun i => C (t i.1)) (fun i => C (t i.1 ^ 2))
  · intro i
    rw [natDegree_C]
    omega
  · intro i
    rw [natDegree_C]
    omega
  · exact fun i => (inside i).1
  · exact fun i => sub i.1
  · intro i
    rw [len]
    exact hl
  · intro i
    rw [len]
  · intro i y hy
    simp only [eval_C, (eq i.1 y).mp hy, and_self]
  · intro i
    left
    rw [eval_C]
    exact miss i
  · intro i j heq same
    simp only [eval_C, ←heq] at same
    have mi := sub_ne_zero.mpr (miss i)
    have mj := sub_ne_zero.mpr (miss j)
    rw [←heq] at mj
    have det : (t i.1 - h (x i)) * (t j.1 - h (x i)) * (t i.1 - t j.1) = 0 := by
      linear_combination same
    have idt := ht (sub_eq_zero.mp ((mul_eq_zero.mp det).resolve_left (mul_ne_zero mi mj)))
    rcases i with ⟨a,b⟩
    rcases j with ⟨c,d⟩
    change a = c at idt
    subst c
    have q : e a b = e a d := Subtype.ext heq
    exact Prod.ext rfl ((e a).injective q)
  · rw [card]
    exact big

  · exact extra t h S ht sub len eq

theorem parabola (D : Finset F) (m k l : ℕ)
    (space : m*l ≤ D.card) (hk : 2 ≤ k) (hl : k ≤ l)
    (labels : m+1 ≤ Fintype.card F)
    (big : (m*(D.card-l)) * (m*(D.card-l)) < Fintype.card F) :
    ∃ f g : F → F, ∃ Z : Finset F, Z.card = m*(D.card-l) ∧
      ∀ z ∈ Z, Bad D k (l+1) f g z := by
  obtain ⟨p,q,U,_,h⟩ := parabolaAux D m k l space hk hl labels big
    (fun _ _ => True) (by intros; trivial)
  exact ⟨p,q,U,h⟩

/-- Unconditional failure at 21,848 errors on any 32,768 distinct field sites. -/
theorem failure (D : Finset F) (hd : D.card = 32768)
    (hq : Fintype.card F = 65537^9) :
    ∃ f g : F → F, ∃ Z : Finset F, Z.card = 65547 ∧
      Fintype.card F < Z.card * 2^128 ∧
      ∀ z ∈ Z, Bad D 2048 (32768-21848) f g z := by
  obtain ⟨f,g,Z,hz,h⟩ := parabola D 3 2048 10919
    (by rw [hd]; decide) (by decide) (by decide)
    (by rw [hq]; decide) (by rw [hd,hq]; decide)
  rw [hd] at hz
  exact ⟨f,g,Z,hz,by rw [hq,hz]; decide,h⟩

#print axioms blocks
#print axioms parabola
#print axioms failure
end Interval
