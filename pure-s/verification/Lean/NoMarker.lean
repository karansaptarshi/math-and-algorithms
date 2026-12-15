import Flat

namespace Pure
open Tree
namespace NoMarker

theorem sub_le {a b : Tree} (h : Sub a b) : leaves a ≤ leaves b := by
  induction h with
  | here => exact Nat.le_refl _
  | left | right => rw [leaves]; omega

theorem small {a : Tree} (size : leaves a < 13) : ¬ Sub guard a :=
  fun h => Nat.not_le_of_lt size (sub_le h)

theorem join {a b : Tree} (big : 7 ≤ leaves a) (ha : ¬ Sub guard a) (hb : ¬ Sub guard b) :
    ¬ Sub guard (a ◁ b) := by
  intro h
  cases h with
  | here => exact (show ¬ 7 ≤ leaves s by decide) big
  | left _ g => exact ha g
  | right _ g => exact hb g

theorem forest {t : Tree} (h : Forest t) : ¬ Sub guard t := by
  induction h with
  | unit => exact small (by decide)
  | pair h _ i j => exact join h.big i j

theorem bit (b : Bool) : ∃ t, Run x t ∧ readBits t = [b] ∧ ¬ Sub guard t := by
  have g : Run x x₀ := .one (.right _ (.root s s s))
  cases b with
  | false => exact ⟨x₀,g,by decide,small (by decide)⟩
  | true => exact ⟨x₁,.snoc g (.root s s w'),by decide,small (by decide)⟩

theorem make (l : List Bool) {t a b} (ht : Forest t) (ha : Forest a) (hb : Forest b) :
    ∃ v, Run (t ◁ a ◁ b) v ∧ readBits v = l ∧ ¬ Sub guard v := by
  induction l generalizing t a b with
  | nil =>
    have h := (ht.pair ha).pair hb
    exact ⟨_,.refl _,h.empty,forest h⟩
  | cons c l tail =>
    induction ht generalizing a b with
    | pair ht hr left _ =>
      obtain ⟨v,r,eq,safe⟩ := left hr ha
      have big := Nat.le_trans ((ht.pair hr).pair ha).big r.mono
      refine ⟨_,r.left b,?_,join big safe (forest hb)⟩
      rw [split (.inr hb.big),eq,hb.empty,List.append_nil]
    | unit =>
      have d := hb.pair (ha.pair hb)
      obtain ⟨v,r,eq,safe⟩ := tail ha hb d
      obtain ⟨m,e,out,hm⟩ := bit c
      have lm : 7 ≤ leaves m := Nat.le_trans (show 7 ≤ leaves x by decide) e.mono
      have big : 7 ≤ leaves (m ◁ (b ◁ (a ◁ b))) := by rw [leaves]; omega
      refine ⟨_,(unfold3 a b).trans (((e.left _).left _).trans (r.right _)),
        ?_,join big (join lm hm (forest d)) safe⟩
      rw [split (.inl big),split (.inr d.big),out,d.empty,eq]
      rfl

end NoMarker

/-- Every finite binary word has a literal pure S witness omitting the
normal separator. Only these selected witnesses need to omit it. -/
theorem safe_words (w : List Bool) : ∃ t, Run G t ∧ readBits t = w ∧ ¬ Sub guard t :=
  NoMarker.make w .unit .unit .unit

end Pure
#print axioms Pure.safe_words
