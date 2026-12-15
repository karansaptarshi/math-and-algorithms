import Std
/-!
Pure S terms and contextual reduction. There is a fixed closed term G
whose reducts realize all finite binary words under a fixed local yield.
The growth proof only keeps one emitted marker per three-step expansion.
-/
namespace Pure
inductive Tree where
  | s
  | app (a b : Tree)
deriving DecidableEq, Repr
open Tree
infixl:72 " ◁ " => Tree.app

inductive Step : Tree → Tree → Prop
  | root (a b c) : Step (s ◁ a ◁ b ◁ c) (a ◁ c ◁ (b ◁ c))
  | left {a b} (c) : Step a b → Step (a ◁ c) (b ◁ c)
  | right {a b} (c) : Step a b → Step (c ◁ a) (c ◁ b)

inductive Run : Tree → Tree → Prop
  | refl (t) : Run t t
  | snoc {t u v} : Run t u → Step u v → Run t v

namespace Run
variable {a b c : Tree}
theorem one (h : Step a b) : Run a b := .snoc (.refl _) h

theorem trans (h : Run a b) (g : Run b c) : Run a c := by
  induction g with
  | refl => exact h
  | snoc _ e ih => exact .snoc ih e

theorem left (t) (h : Run a b) : Run (a ◁ t) (b ◁ t) := by
  induction h with
  | refl => exact .refl _
  | snoc _ e ih => exact .snoc ih (.left t e)

theorem right (t) (h : Run a b) : Run (t ◁ a) (t ◁ b) := by
  induction h with
  | refl => exact .refl _
  | snoc _ e ih => exact .snoc ih (.right t e)
end Run

def leaves : Tree → Nat
  | s => 1
  | app a b => leaves a + leaves b

theorem leaves_pos (t) : 0 < leaves t := by
  induction t <;> simp only [leaves] <;> omega

theorem Step.mono {a b} (h : Step a b) : leaves a ≤ leaves b := by
  induction h with
  | root a b c => have := leaves_pos c; simp only [leaves]; omega
  | left | right => simp only [leaves]; omega

theorem Run.mono {a b} (h : Run a b) : leaves a ≤ leaves b := by
  induction h with
  | refl => exact Nat.le_refl _
  | snoc _ e ih => exact Nat.le_trans ih e.mono

def w := s ◁ s ◁ s ◁ s
def w' := s ◁ s ◁ (s ◁ s)
def x := s ◁ s ◁ s ◁ w
def x₀ := s ◁ s ◁ s ◁ w'
def x₁ := s ◁ w' ◁ (s ◁ w')
def P := s ◁ (s ◁ (s ◁ x))
def G := P ◁ P ◁ P

def readBits : Tree → List Bool
  | s => []
  | app a b =>
    if a ◁ b = x₀ then [false]
    else if a ◁ b = x₁ then [true]
    else readBits a ++ readBits b

theorem split {a b} (h : 7 ≤ leaves a ∨ 7 ≤ leaves b) :
    readBits (a ◁ b) = readBits a ++ readBits b := by
  have ne₀ : a ◁ b ≠ x₀ := by
    intro e
    unfold x₀ at e
    cases e
    revert h
    decide
  have ne₁ : a ◁ b ≠ x₁ := by
    intro e
    unfold x₁ at e
    cases e
    revert h
    decide
  rw [readBits, ite_eq_right ne₀, ite_eq_right ne₁]

inductive Forest : Tree → Prop
  | unit : Forest P
  | pair {a b} : Forest a → Forest b → Forest (a ◁ b)

theorem Forest.big {t} (h : Forest t) : 7 ≤ leaves t := by
  induction h with
  | unit => decide
  | pair => rw [leaves]; omega

theorem Forest.empty {t} (h : Forest t) : readBits t = [] := by
  induction h with
  | unit => decide
  | pair a _ i j => rw [split (.inl a.big), i, j]; rfl

theorem mark (b : Bool) : ∃ t, Run x t ∧ readBits t = [b] := by
  have a : Run x x₀ := .one (.right _ (.root s s s))
  cases b with
  | false => exact ⟨x₀, a, by decide⟩
  | true => exact ⟨x₁, .snoc a (.root s s w'), by decide⟩

theorem unfold3 (a b : Tree) :
    Run (P ◁ a ◁ b) (x ◁ (b ◁ (a ◁ b)) ◁ (a ◁ b ◁ (b ◁ (a ◁ b)))) := by
  exact .snoc (.snoc (.one (.root (s ◁ (s ◁ x)) a b))
    (.root (s ◁ x) b (a ◁ b))) (.root x (a ◁ b) (b ◁ (a ◁ b)))

theorem words (l : List Bool) {t a b} (ht : Forest t) (ha : Forest a) (hb : Forest b) :
    ∃ v, Run (t ◁ a ◁ b) v ∧ readBits v = l := by
  induction l generalizing t a b with
  | nil => exact ⟨_, .refl _, ((ht.pair ha).pair hb).empty⟩
  | cons bit l tail =>
    induction ht generalizing a b with
    | pair ht hr left _ =>
      obtain ⟨v, r, eq⟩ := left hr ha
      exact ⟨_, r.left b, by rw [split (.inr hb.big), eq, hb.empty, List.append_nil]⟩
    | unit =>
      have d := hb.pair (ha.pair hb)
      obtain ⟨v, r, eq⟩ := tail ha hb d
      obtain ⟨m, e, out⟩ := mark bit
      refine ⟨_, (unfold3 a b).trans (((e.left _).left _).trans (r.right _)), ?_⟩
      have big : 7 ≤ leaves (m ◁ (b ◁ (a ◁ b))) := by
        rw [leaves]; have := d.big; omega
      rw [split (.inl big), split (.inr d.big), out, d.empty, eq]
      rfl

theorem all_words (l : List Bool) : ∃ v, Run G v ∧ readBits v = l :=
  words l .unit .unit .unit

end Pure
#print axioms Pure.all_words
