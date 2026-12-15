import Bridge
/-!
A first-hit detector can replace edge labels. Forgetting the first-hit
condition gives the full product relation, even on this same input.
-/
namespace Pure
open Tree
def Opened (t : Tree) := ∃ a b, t = s ◁ a ◁ b

def AtFirst (l : List Bool) (t : Tree) : Prop :=
  ∃ u, Run (start l) u ∧ ¬ Opened u ∧ Step u t ∧ Opened t

theorem no_back {u v} (op : Opened u) (g : Run u v) :
    Opened v := by
  obtain ⟨a,b,rfl⟩ := op
  exact only_once g

theorem first_iff {l t} : AtFirst l t ↔ Observed l t := by
  constructor
  · rintro ⟨u,h,n,e,z⟩
    rcases shape h with ⟨c,_,rfl⟩ | done
    · unfold top at e
      cases e with
      | root => exact ⟨_,_,_,h,rfl⟩
      | left _ f =>
        rcases two_args f with ⟨_,_,d⟩ | ⟨_,_,d⟩
        · exact (stuck d).elim
        · obtain ⟨_,_,g⟩ := one_arg d
          exact (normal _ g).elim
      | right =>
        obtain ⟨_,_,y⟩ := z
        cases y
    · exact (n done).elim
  · intro h
    obtain ⟨c,r,rfl⟩ := observe_iff.mp h
    refine ⟨_,r.right _,?_,.root _ _ _,⟨_,_,rfl⟩⟩
    rintro ⟨_,_,e⟩
    cases e

theorem later_product (i a b : List Bool) :
    ∃ v t, AtFirst i v ∧ Run v t ∧ readPair t = some (a,i,b) := by
  obtain ⟨u,hu,eu⟩ := all_words a
  obtain ⟨w,hw,ew⟩ := all_words b
  have first : AtFirst i (s ◁ G ◁ (s ◁ N i ◁ G)) :=
    first_iff.mpr (observe_iff.mpr ⟨G,.refl _,rfl⟩)
  refine ⟨_,_,first,((hu.right s).left _).trans ((hw.right (s ◁ N i)).right _),?_⟩
  simp [readPair,input_ok,eu,ew]

namespace TM
open Local
variable {A Q : Type} (T : TM A Q)

theorem first_hit (C : Code (Option (Cell A Q))) {t} (live : T.stop t.state = false) (o) :
    (∃ v, AtFirst (C.bits (input t)) v ∧
      Detect T.block.fifo C T.block.initial v State.halt o) ↔
      ∃ y, T.Halts t y ∧ o = input y := by
  simp only [first_iff]
  exact T.correct C live o
end TM
end Pure
#print axioms Pure.TM.first_hit
#print axioms Pure.later_product
