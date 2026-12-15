import Tangents

namespace Interval
open Finset
variable {F : Type} [Field F]

/-- Output of the separate algebraic argument, up to the end of section 4
and the aggregate degree counts in section 5 of Extraction.md. The
quantifier on L allows the auxiliary polynomials to use the algebraic closure. -/
def Split [DecidableEq F] (D Z : Finset F) (f g : F → F) : Prop :=
  ∃ (G : Finset (Family F)) (E S : Finset F),
    G.card ≤ 5 ∧ E.card ≤ 240 ∧ (∀ i ∈ G, Good i) ∧
    (∀ z ∈ Z, z ∈ E ∨ z ∈ S ∨ ∃ i ∈ G, z ∈ Hits D Z f g i) ∧
    ∃ (L : Type) (_ : Field L) (u : F →+* L), Nonempty (Tangents D S f g u)

theorem exceptions [DecidableEq F] (D Z : Finset F) (f g : F → F)
    (domain : D.card = 32768) (hyp : Split D Z f g) :
    ∃ (G : Finset (Family F)) (E : Finset F),
      G.card ≤ 5 ∧ E.card ≤ 15618 ∧ (∀ i ∈ G, Good i) ∧
      (∀ z ∈ Z, z ∈ E ∨ ∃ i ∈ G, z ∈ Hits D Z f g i) := by
  obtain ⟨G,E,S,ng,ne,good,inc,L,field,u,⟨t⟩⟩ := hyp
  have ns := tangent_cap D S f g u domain t
  have v := card_union_le E S
  refine ⟨G,E ∪ S,ng,by omega,good,?_⟩
  intro z hz
  rcases inc z hz with h|h|h
  · exact Or.inl (mem_union_left _ h)
  · exact Or.inl (mem_union_right _ h)
  exact Or.inr h

def Algebra [DecidableEq F] (D : Finset F) : Prop :=
  ∀ (f g : F → F) (Z : Finset F), Z.card = 65545 →
    (∀ z ∈ Z, Bad D 2048 10921 f g z) → Split D Z f g

theorem algebra_to_cover [DecidableEq F] (D : Finset F) (hd : D.card = 32768)
    (h : Algebra D) : Extraction D := by
  intro f g Z size w
  obtain ⟨G,E,m,n,k,p⟩ := exceptions D Z f g hd (h f g Z size w)
  exact ⟨G,E,m,by omega,k,p⟩

/-- The finite target, conditional only on the algebraic certificate. -/
theorem from_algebra [Fintype F] [DecidableEq F] (D : Finset F) (domain : D.card = 32768)
    (field : Fintype.card F = 65537^9) (h : Algebra D) :
    (∀ (f g : F → F) (Z : Finset F), (∀ z ∈ Z, Bad D 2048 10921 f g z) → Z.card ≤ 65544) ∧
    (∃ f g : F → F, ∃ Z : Finset F, Z.card = 65544 ∧ ∀ z ∈ Z, Bad D 2048 10921 f g z) ∧
    (∀ r, Safe D (fun _ _ => True) r ↔ r ≤ 21847) :=
  sharp D domain field (algebra_to_cover D domain h)

#print axioms exceptions
#print axioms algebra_to_cover
#print axioms from_algebra
end Interval
