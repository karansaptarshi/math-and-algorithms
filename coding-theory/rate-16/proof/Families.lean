import Decision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace Interval
open Polynomial Finset
variable {F : Type} [Field F]
abbrev Family (F : Type) [Field F] := F[X] × F[X]

def Good (C : Family F) : Prop := C.1.natDegree < 2048 ∧ C.2.natDegree < 2048

noncomputable def Joint (D : Finset F) (f g : F → F) (C : Family F) : Finset F := by
  classical
  exact D.filter fun x => C.1.eval x = f x ∧ C.2.eval x = g x

noncomputable def Hits (D Z : Finset F) (f g : F → F) (C : Family F) : Finset F := by
  classical
  exact Z.filter fun z => Row D 2048 10921 f g z (C.1+Polynomial.C z*C.2)

theorem joint_iff {D : Finset F} {f g : F → F} {C : Family F} {x : F} :
    x ∈ Joint D f g C ↔ x ∈ D ∧ C.1.eval x = f x ∧ C.2.eval x = g x := by
  classical
  exact mem_filter

theorem joint_sub (D : Finset F) (f g : F → F) (C : Family F) : Joint D f g C ⊆ D :=
  fun _ hx => (joint_iff.mp hx).1

theorem hits_iff {D Z : Finset F} {f g : F → F} {C : Family F} {z : F} :
    z ∈ Hits D Z f g C ↔ z ∈ Z ∧ Row D 2048 10921 f g z (C.1+Polynomial.C z*C.2) := by
  classical
  exact mem_filter

theorem many_joint (D Z : Finset F) (f g : F → F) (C : Family F)
    (domain : D.card = 32768) (h : 256 ≤ (Hits D Z f g C).card) :
    10836 ≤ (Joint D f g C).card := by
  classical
  obtain ⟨U,s,k⟩ := exists_subset_card_eq h
  have b := incidence D U f g C.1 C.2 10921 (by
    intro z hz
    obtain ⟨_,_,T,tD,sz,e,_⟩ := hits_iff.mp (s hz)
    refine le_trans sz (card_le_card ?_)
    intro x hx
    have v := e x hx
    rw [eval_add,eval_mul,eval_C] at v
    exact mem_filter.mpr ⟨tD hx,v⟩)
  change U.card * (10921 - (Joint D f g C).card) ≤ D.card - (Joint D f g C).card at b
  rw [k,domain] at b
  omega

theorem pair_bound [DecidableEq F] (D : Finset F) (f g : F → F)
    (A B : Family F) (a : Good A) (b : Good B) (ne : A ≠ B) :
    (Joint D f g A ∩ Joint D f g B).card ≤ 2047 := by
  by_contra! h
  apply ne
  apply Prod.ext
  · apply unique (S := Joint D f g A ∩ Joint D f g B) a.1 b.1 (by omega)
    intro x hx
    obtain ⟨u,v⟩ := mem_inter.mp hx
    exact (joint_iff.mp u).2.1.trans (joint_iff.mp v).2.1.symm
  · apply unique (S := Joint D f g A ∩ Joint D f g B) a.2 b.2 (by omega)
    intro x hx
    obtain ⟨u,v⟩ := mem_inter.mp hx
    exact (joint_iff.mp u).2.2.trans (joint_iff.mp v).2.2.symm

omit [Field F] in
/-- Union lower bound by finitely many degree-limited pair intersections. -/
theorem union_bound {I : Type} [DecidableEq F] (G : Finset I) (U : I → Finset F)
    (large : ∀ i ∈ G, 10836 ≤ (U i).card)
    (pair : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → (U i ∩ U j).card ≤ 2047) :
    2 * G.card * 10836 ≤ 2 * (G.biUnion U).card + (G.card * (G.card-1)) * 2047 := by
  classical
  induction G using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    have prev := ih (fun j hj => large j (mem_insert_of_mem hj))
      (fun j hj k hk => pair j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    have inc : U i ∩ s.biUnion U ⊆ s.biUnion (fun j => U i ∩ U j) := by
      intro x hx
      obtain ⟨e,t⟩ := mem_inter.mp hx
      obtain ⟨j,hj,q⟩ := mem_biUnion.mp t
      exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨e,q⟩⟩
    have hcard : (U i ∩ s.biUnion U).card ≤ s.card * 2047 :=
      (card_le_card inc).trans (card_biUnion_le_card_mul _ _ _ (fun j hj =>
        pair i (mem_insert_self i s) j (mem_insert_of_mem hj) (by rintro rfl;contradiction)))
    have ei := large i (mem_insert_self i s)
    have un := card_union_add_card_inter (U i) (s.biUnion U)
    rw [card_insert_of_notMem h,biUnion_insert]
    have step : (s.card+1)*(s.card+1-1) = s.card*(s.card-1)+2*s.card := by
      cases s.card <;> simp; ring
    rw [step]
    linarith only [prev, hcard, ei, un]

theorem at_least_three [DecidableEq F] (G : Finset (Family F)) (D : Finset F) (f g : F → F)
    (large : ∀ i ∈ G, 10836 ≤ (Joint D f g i).card)
    (good : ∀ i ∈ G, Good i)
    (lo : 3 ≤ G.card) (hi : G.card ≤ 5) :
    let U := G.biUnion (Joint D f g)
    26367 ≤ U.card ∧ (4 ≤ G.card → 31062 ≤ U.card) := by
  have h := union_bound G (Joint D f g) large
    (fun i hi j hj => pair_bound D f g i j (good i hi) (good j hj))
  have e : G.card = 3 ∨ G.card = 4 ∨ G.card = 5 := by omega
  intro U
  unfold U
  rcases e with a|a|a <;> rw [a] at h ⊢ <;> omega

#print axioms many_joint
#print axioms pair_bound
#print axioms union_bound
#print axioms at_least_three
end Interval
