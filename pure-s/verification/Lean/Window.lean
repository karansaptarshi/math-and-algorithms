import Scan
import First
namespace Pure
open Tree

def tailCode (i : List Bool) := N (i ++ [true])
def packet (i : List Bool) := s ◁ guard ◁ tailCode i

def send (i : List Bool) := top s (s ◁ packet i) G
def copied (i : List Bool) (t : Tree) := s ◁ t ◁ (s ◁ packet i ◁ t)

def Window (i : List Bool) (t : Tree) : Prop :=
  ∃ u, Run (send i) u ∧ ¬ Opened u ∧ Step u t ∧ Opened t

theorem chain_fixed (k : Nat) {v} : ¬ Step (chain k) v := by
  induction k generalizing v with
  | zero => exact stuck
  | succ k ih =>
    intro h
    obtain ⟨u,_,e⟩ := one_arg h
    exact ih e

theorem packet_fixed (i) {v} : ¬ Step (packet i) v := by
  intro h
  rcases two_args h with ⟨_,_,e⟩|⟨_,_,e⟩
  · exact chain_fixed 12 e
  · exact normal _ e

theorem send_shape {i t} (h : Run (send i) t) :
    (∃ c, Run G c ∧ t = top s (s ◁ packet i) c) ∨ Opened t := by
  induction h with
  | refl => exact .inl ⟨_, .refl _, rfl⟩
  | snoc _ e ih =>
    rcases ih with ⟨c,r,rfl⟩ | done
    · unfold top at e
      cases e with
      | root => exact .inr ⟨_,_,rfl⟩
      | right _ f => exact .inl ⟨_, .snoc r f, rfl⟩
      | left _ f =>
        rcases two_args f with ⟨v,_,d⟩ | ⟨v,_,d⟩
        · exact (stuck d).elim
        · obtain ⟨_,_,b⟩ := one_arg d
          exact (packet_fixed _ b).elim
    · exact .inr (no_back done (.one e))

theorem window_iff {i t} : Window i t ↔ ∃ c, Run G c ∧ t = copied i c := by
  constructor
  · rintro ⟨u,h,n,e,z⟩
    rcases send_shape h with ⟨c,r,rfl⟩ | done
    · unfold top at e
      cases e with
      | root => exact ⟨_,r,rfl⟩
      | left _ f =>
        rcases two_args f with ⟨_,_,d⟩ | ⟨_,_,d⟩
        · exact (stuck d).elim
        · obtain ⟨_,_,g⟩ := one_arg d
          exact (packet_fixed _ g).elim
      | right =>
        obtain ⟨_,_,y⟩ := z
        cases y
    · exact (n done).elim
  · rintro ⟨c,r,rfl⟩
    refine ⟨_,r.right _,?_,.root _ _ _,⟨_,_,rfl⟩⟩
    rintro ⟨_,_,e⟩
    cases e

theorem not_chain (i k) : tailCode i ≠ chain k := by
  induction i generalizing k with
  | nil => cases k <;> intro h <;> cases h
  | cons b i ih =>
    cases b with
    | true => cases k <;> intro h <;> cases h
    | false =>
      cases k with
      | zero => intro h;cases h
      | succ k =>
        intro h
        exact ih k (Tree.app.inj h).2

theorem clean_tail (i) : occurs guard (tailCode i) = 0 := by
  have q : occurs guard s = 0 := by decide
  have z : occurs guard (s ◁ (s ◁ s)) = 0 := by decide
  induction i with
  | nil => decide
  | cons b i ih =>
    have ne := not_chain (b::i) 12
    change tailCode (b::i) ≠ guard at ne
    cases b
    · change (if tailCode (false::i) = guard then 1 else 0) +
        (occurs guard s + occurs guard (tailCode i)) = 0
      simp [ne,q,ih]
    · change (if tailCode (true::i) = guard then 1 else 0) +
        (occurs guard (s ◁ (s ◁ s)) + occurs guard (tailCode i)) = 0
      simp [ne,z,ih]

theorem copy_guard (i) {u} (r : Run G u) (h : ¬Sub guard u) : hits guard (flat (copied i u)) = 1 := by
  have base : occurs guard guard = 1 := by decide
  have q : occurs guard s = 0 := by decide
  have aux (a : Tree) (n : a ≠ chain 11) : occurs guard (s ◁ a) = occurs guard a := by
    have ne : s ◁ a ≠ guard := fun e => n (Tree.app.inj e).2
    rw [occurs,ite_eq_right ne,q];omega
  have two (a b : Tree) : occurs guard (s ◁ a ◁ b) = occurs guard (s ◁ a) + occurs guard b := by
    rw [occurs,ite_eq_right (by intro e;cases e),Nat.zero_add]
  have small : u ≠ chain 11 := by
    intro e
    -- A chain of length eleven would create an extra guard at the wrapper.
    subst u
    exact (show ¬ leaves G ≤ leaves (chain 11) by decide) r.mono
  rw [num_hits,copied,two,two,aux _ small,aux _ (by unfold packet;intro e;cases e),
    packet,two,aux _ (by decide),base,clean_tail,none_hit h]

end Pure
#print axioms Pure.window_iff

