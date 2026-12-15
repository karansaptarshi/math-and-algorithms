import Garden
/-!
Observe only the first top-level contraction. The surviving head has two
arguments and never again contracts at the top. The two readers receive
disjoint occurrences. The proof quantifies over unrestricted evaluation.
-/
namespace Pure
open Tree
def N : List Bool → Tree
  | [] => s
  | false :: l => s ◁ N l
  | true :: l => s ◁ (s ◁ s) ◁ N l

def inp : Tree → List Bool
  | app s v => false :: inp v
  | app (app s (app s s)) v => true :: inp v
  | _ => []

theorem input_ok (l) : inp (N l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [N, inp, ih]

theorem stuck {u} : ¬ Step s u := by intro h; cases h

theorem one_arg {a u} (h : Step (s ◁ a) u) :
    ∃ v, u = s ◁ v ∧ Step a v := by
  cases h with
  | left _ e => exact (stuck e).elim
  | right _ e => exact ⟨_, rfl, e⟩

theorem two_args {a b u} (h : Step (s ◁ a ◁ b) u) :
    (∃ v, u = s ◁ v ◁ b ∧ Step a v) ∨ (∃ v, u = s ◁ a ◁ v ∧ Step b v) := by
  cases h with
  | left _ e =>
    obtain ⟨v,rfl,f⟩ := one_arg e
    exact .inl ⟨_,rfl,f⟩
  | right _ e => exact .inr ⟨_,rfl,e⟩

theorem normal (l) {u} : ¬ Step (N l) u := by
  induction l generalizing u with
  | nil => exact stuck
  | cons bit l ih =>
    intro h
    cases bit with
    | false =>
      obtain ⟨v,_,e⟩ := one_arg h
      exact ih e
    | true =>
      rcases two_args h with ⟨v,_,e⟩ | ⟨v,_,e⟩
      · obtain ⟨z,_,f⟩ := one_arg e
        exact stuck f
      · exact ih e

def start (l : List Bool) := s ◁ s ◁ (s ◁ N l) ◁ G

def top (a b c : Tree) := s ◁ a ◁ b ◁ c
def fired (a b c : Tree) := a ◁ c ◁ (b ◁ c)

def Observed (l : List Bool) (v : Tree) : Prop :=
  ∃ a b c, Run (start l) (top a b c) ∧ v = fired a b c

theorem shape {l t} (h : Run (start l) t) :
    (∃ c, Run G c ∧ t = top s (s ◁ N l) c) ∨ (∃ a b, t = s ◁ a ◁ b) := by
  induction h with
  | refl => exact .inl ⟨_, .refl _, rfl⟩
  | snoc _ e ih =>
    rcases ih with ⟨c,r,rfl⟩ | ⟨a,b,rfl⟩
    · unfold top at e
      cases e with
      | root => exact .inr ⟨_,_,rfl⟩
      | right _ f => exact .inl ⟨_, .snoc r f, rfl⟩
      | left _ f =>
        rcases two_args f with ⟨v,_,d⟩ | ⟨v,_,d⟩
        · exact (stuck d).elim
        · obtain ⟨_,_,b⟩ := one_arg d
          exact (normal _ b).elim
    · right
      rcases two_args e with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> exact ⟨_,_,rfl⟩

theorem only_once {a b t} (h : Run (s ◁ a ◁ b) t) : ∃ u v, t = s ◁ u ◁ v := by
  induction h with
  | refl => exact ⟨_,_,rfl⟩
  | snoc _ e ih =>
    obtain ⟨_,_,rfl⟩ := ih
    rcases two_args e with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> exact ⟨_,_,rfl⟩

theorem observe_iff {l v} : Observed l v ↔
    ∃ c, Run G c ∧ v = s ◁ c ◁ (s ◁ N l ◁ c) := by
  constructor
  · rintro ⟨a,b,c,h,rfl⟩
    rcases shape h with ⟨u,r,e⟩ | ⟨u,w,e⟩
    · unfold top at e
      cases e
      exact ⟨_,r,rfl⟩
    · unfold top at e
      cases e
  · rintro ⟨c,r,rfl⟩
    exact ⟨_,_,_, r.right _,rfl⟩

theorem really_reached {l v} (h : Observed l v) : Run (start l) v := by
  obtain ⟨a,b,c,r,rfl⟩ := h
  exact .snoc r (.root a b c)

/-- This pattern binds two variables independently. There is no subtree equality test. -/
def readPair : Tree → Option (List Bool × List Bool × List Bool)
  | app (app s u) (app (app s i) v) => some (readBits u, inp i, readBits v)
  | _ => none

theorem relation (l a b c : List Bool) :
    (∃ v, Observed l v ∧ readPair v = some (a,b,c)) ↔ a = c ∧ b = l := by
  constructor
  · rintro ⟨v,h,r⟩
    obtain ⟨t,_,rfl⟩ := observe_iff.mp h
    simp only [readPair,input_ok, Option.some.injEq, Prod.mk.injEq] at r
    obtain ⟨rfl,rfl,rfl⟩ := r
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨v,h,r⟩ := all_words a
    refine ⟨_,observe_iff.mpr ⟨v,h,rfl⟩,?_⟩
    simp only [readPair,input_ok,r]
end Pure
#print axioms Pure.only_once
#print axioms Pure.relation
