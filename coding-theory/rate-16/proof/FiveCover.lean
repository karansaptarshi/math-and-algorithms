import Charging

namespace Interval
open Polynomial Finset
variable {F : Type} [Field F]

/-- At most five affine message families cover the witnesses, allowing an
exceptional set. Families may coincide and coverage need not be disjoint. -/
def MostlyCovered (D Z : Finset F) (f g : F → F) : Prop :=
  ∃ (G : Finset (Family F)) (E : Finset F),
    G.card ≤ 5 ∧ E.card ≤ 18000 ∧ (∀ i ∈ G, Good i) ∧
    (∀ z ∈ Z, z ∈ E ∨ ∃ i ∈ G, z ∈ Hits D Z f g i)

theorem rich_cap [DecidableEq F] (D Z : Finset F) (f g : F → F)
    (domain : D.card = 32768) (G : Finset (Family F)) (n : G.card ≤ 5)
    (good : ∀ i ∈ G, Good i) (large : ∀ i ∈ G, 10836 ≤ (Joint D f g i).card)
    (flat : Flat G) :
    (G.biUnion (Hits D Z f g)).card ≤ 45570 := by
  by_cases h : G.card ≤ 2
  · have m := card_biUnion_le_card_mul G (Hits D Z f g) 21848 (by
      intro i hi
      have b := graph_capacity D (Hits D Z f g i) 2048 10921 f g i.1 i.2
        (good i hi).1 (good i hi).2 (fun _ hz => (hits_iff.mp hz).2)
      omega)
    omega
  have u := at_least_three G D f g large good (by omega) n
  have e := charging D Z f g G good flat
  let U := G.biUnion (Joint D f g)
  change 26367 ≤ U.card ∧ (4 ≤ G.card → 31062 ≤ U.card) at u
  change _ ≤ U.card + (D.card-U.card) * G.card at e
  have sub : U ⊆ D := by
    intro x hx
    obtain ⟨i,_,v⟩ := mem_biUnion.mp hx
    exact joint_sub D f g i v
  have b := card_le_card sub
  have cases : G.card = 3 ∨ G.card = 4 ∨ G.card = 5 := by omega
  rcases cases with c|c|c <;> rw [c] at e <;> omega

/-- The combinatorial endgame requires only sparse affine coverage.
The polynomial extraction of that coverage is a separate question. -/
theorem covered_cap (D Z : Finset F) (f g : F → F)
    (domain : D.card = 32768) (w : ∀ z ∈ Z, Bad D 2048 10921 f g z)
    (cover : MostlyCovered D Z f g) : Z.card ≤ 65544 := by
  classical
  obtain ⟨G,E,ng,ne,good,inc⟩ := cover
  let R := G.filter (fun i => 256 ≤ (Hits D Z f g i).card)
  have sub : R ⊆ G := filter_subset _ _
  have reg : ∀ i ∈ R, Good i := fun i hi => good i (sub hi)
  have big : ∀ i ∈ R, 10836 ≤ (Joint D f g i).card :=
    fun i hi => many_joint D Z f g i domain (mem_filter.mp hi).2
  by_cases flat : Flat R
  · have mr := rich_cap D Z f g domain R ((card_le_card sub).trans ng) reg big flat
    have low := card_biUnion_le_card_mul (G \ R) (Hits D Z f g) 255 (by
      intro i hi
      obtain ⟨ig,ir⟩ := mem_sdiff.mp hi
      by_contra! hm
      exact ir (mem_filter.mpr ⟨ig,hm⟩))
    have le : (G \ R).card ≤ G.card := card_le_card sdiff_subset
    have zsub : Z ⊆ E ∪ (R.biUnion (Hits D Z f g) ∪ (G \ R).biUnion (Hits D Z f g)) := by
      intro z hz
      rcases inc z hz with v|⟨i,hi,p⟩
      · exact mem_union_left _ v
      apply mem_union_right
      by_cases ir : i ∈ R
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i,ir,p⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hi,ir⟩,p⟩)
    have c := (card_le_card zsub).trans (card_union_le _ _)
    have d := card_union_le (R.biUnion (Hits D Z f g)) ((G \ R).biUnion (Hits D Z f g))
    omega
  · have t := nonflat D f g R reg big flat
    exact triangle_cap D Z 2048 10696 21847 f g domain (by decide) (by decide)
      (by decide) t w

/-- All the non-formal work needed for the upper is isolated here. -/
def Extraction (D : Finset F) : Prop :=
  ∀ (f g : F → F) (Z : Finset F), Z.card = 65545 →
    (∀ z ∈ Z, Bad D 2048 10921 f g z) → MostlyCovered D Z f g

theorem extracted_cap (D Z : Finset F) (f g : F → F) (domain : D.card = 32768)
    (h : Extraction D) (w : ∀ z ∈ Z, Bad D 2048 10921 f g z) : Z.card ≤ 65544 := by
  by_contra! big
  obtain ⟨U,s,c⟩ := exists_subset_card_eq (show 65545 ≤ Z.card by omega)
  have m : ∀ z ∈ U, Bad D 2048 10921 f g z := fun z hz => w z (s hz)
  have e := covered_cap D U f g domain m (h f g U c m)
  omega

theorem sharp [Fintype F] (D : Finset F) (domain : D.card = 32768)
    (field : Fintype.card F = 65537^9) (h : Extraction D) :
    (∀ (f g : F → F) (Z : Finset F), (∀ z ∈ Z, Bad D 2048 10921 f g z) → Z.card ≤ 65544) ∧
    (∃ f g : F → F, ∃ Z : Finset F, Z.card = 65544 ∧ ∀ z ∈ Z, Bad D 2048 10921 f g z) ∧
    (∀ r, Safe D (fun _ _ => True) r ↔ r ≤ 21847) := by
  refine ⟨fun f g Z => extracted_cap D Z f g domain h,?_,?_⟩
  · obtain ⟨f,g,Z,_,len,w⟩ := (triangle_interval D domain (by rw [field];decide)
      21847 (by decide) (by decide)).2
    exact ⟨f,g,Z,len,w⟩
  · intro r
    constructor
    · intro hs
      exact (threshold D domain field r).mp (fun f g Z _ w => hs f g Z trivial w)
    · intro hr f g Z _ w
      have e := extracted_cap D Z f g domain h (fun z hz => weaken (w z hz) (by omega))
      have b : Fintype.card F / 2^128 = 65545 := by rw [field];decide
      omega

#print axioms rich_cap
#print axioms covered_cap
#print axioms extracted_cap
#print axioms sharp
end Interval
