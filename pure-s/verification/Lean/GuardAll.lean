import NoMarker
/-!
The separator can be chosen independently of the reduction path.
A small closed tree grammar omits the normal term S (S S) and is
invariant under every contextual contraction starting inside G.
-/
namespace Pure
open Tree
namespace NoMarker

inductive Heavy : Tree → Prop
  | base : Heavy w
  | reduced : Heavy w'
  | one {b} : Heavy b → Heavy (s ◁ b)
  | two {b} : Heavy b → Heavy (s ◁ s ◁ b)
  | three {b} : Heavy b → Heavy (s ◁ s ◁ s ◁ b)
  | pair {a b} : Heavy a → Heavy b → Heavy (a ◁ b)

def Piece (a : Tree) : Prop := a = s ∨ a = s ◁ s ∨ a = s ◁ s ◁ s ∨ Heavy a
variable {a b c d : Tree}

theorem decompose (h : Piece (a ◁ b)) : Piece a ∧ Piece b := by
  rcases h with e|e|e|h
  · cases e
  · cases e; simp [Piece]
  · cases e; simp [Piece]
  · cases h <;> simp [Piece, *]

theorem attach (ha : Piece a) (hb : Heavy b) : Heavy (a ◁ b) := by
  rcases ha with rfl|rfl|rfl|h
  · exact .one hb
  · exact .two hb
  · exact .three hb
  · exact .pair h hb

theorem keep_root (g : Heavy (s ◁ a ◁ b ◁ c)) : Heavy (a ◁ c ◁ (b ◁ c)) := by
  have all : Piece (s ◁ a ◁ b ◁ c) := .inr (.inr (.inr g))
  have ab := decompose (decompose all).1
  have ha := (decompose ab.1).2
  cases g with
  | base => exact .reduced
  | three h | pair _ h => exact .pair (attach ha h) (attach ab.2 h)

theorem still₁ (g : Step s a) : False := by cases g
theorem still₂ (g : Step (s ◁ s) a) : False := by
  cases g with
  | left _ e | right _ e => exact still₁ e
theorem still₃ (g : Step (s ◁ s ◁ s) a) : False := by
  cases g with
  | left _ e => exact still₂ e
  | right _ e => exact still₁ e

theorem keep (g : Step a b) (h : Heavy a) : Heavy b := by
  induction g with
  | root => exact keep_root h
  | left _ e ih =>
    cases h with
    | base | three => exact (still₃ e).elim
    | reduced | two => exact (still₂ e).elim
    | one => exact (still₁ e).elim
    | pair l r => exact .pair (ih l) r
  | right _ e ih =>
    cases h with
    | base => exact (still₁ e).elim
    | reduced => exact (still₂ e).elim
    | one r => exact .one (ih r)
    | two r => exact .two (ih r)
    | three r => exact .three (ih r)
    | pair l r => exact .pair l (ih r)

theorem preserves (g : Run a b) (h : Heavy a) : Heavy b := by
  induction g with
  | refl => exact h
  | snoc _ e ih => exact keep e ih

theorem mass (h : Heavy a) : 4 ≤ leaves a := by
  induction h with
  | base | reduced => decide
  | _ => simp only [leaves] <;> omega

theorem join_short (ne : a ◁ b ≠ chain 2)
    (ha : ¬ Sub (chain 2) a) (hb : ¬ Sub (chain 2) b) : ¬ Sub (chain 2) (a ◁ b) := by
  intro e
  cases e with
  | here => exact ne rfl
  | left _ t => exact ha t
  | right _ t => exact hb t

theorem excluded (h : Heavy a) : ¬ Sub (chain 2) a := by
  have hs : ¬ Sub (chain 2) s := by intro e; cases e
  have hss := join_short (a := s) (b := s) (by decide) hs hs
  have hsss := join_short (a := s ◁ s) (b := s) (by decide) hss hs
  induction h with
  | base => exact join_short (by decide) hsss hs
  | reduced => exact join_short (by decide) hss hss
  | one h ih =>
    apply join_short _ hs ih
    intro e
    have g := mass h
    cases e
    exact (show ¬ 4 ≤ leaves (s ◁ s) by decide) g
  | two _ ih => exact join_short (by intro e;cases e) hss ih
  | three _ ih => exact join_short (by intro e;cases e) hsss ih
  | pair h _ ih ik =>
    apply join_short _ ih ik
    intro e
    have g := mass h
    cases e
    exact (show ¬ 4 ≤ leaves s by decide) g

theorem sub_trans (h : Sub a b) (g : Sub b c) : Sub a c := by
  induction g with
  | here => exact h
  | left _ _ ih => exact .left _ ih
  | right _ _ ih => exact .right _ ih

theorem in_chain (n : Nat) : Sub (chain 2) (chain (2+n)) := by
  induction n with
  | zero => exact .here _
  | succ n ih => exact .right _ ih

end NoMarker

theorem short_safe {t : Tree} (r : Run G t) : ¬ Sub (chain 2) t := by
  have p : NoMarker.Heavy P := .one (.one (.one (.three .base)))
  exact NoMarker.excluded (NoMarker.preserves r (.pair (.pair p p) p))

theorem all_safe {t : Tree} (r : Run G t) : ¬ Sub guard t :=
  fun h => short_safe r (NoMarker.sub_trans (NoMarker.in_chain 10) h)

end Pure
#print axioms Pure.short_safe
#print axioms Pure.all_safe
