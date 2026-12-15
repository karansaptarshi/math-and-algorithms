import TwoReads

/-!
Abstract all hidden regions by one nonnegative integer per boundary.
The resulting relation preserves the whole sequence of earlier cuts
and the precise final tree.
-/

namespace Pure.TwoReads
open Tree

abbrev Hist := List (List (Option Bool))

inductive Sized : Tree → Nat → Tree → Prop
  | init (u) : Sized u 0 u
  | add {u v t d} : Sized u d v → Split v t → Sized u (d+1) t

variable {x y z : Tree} {d : Nat}

theorem more_leaf (h : Split x y) : leaves y = leaves x + 1 := by
  induction h <;> simp only [leaves] <;> omega

theorem sizeOfRun (r : Many x y) : ∃ d, Sized x d y := by
  induction r with
  | refl => exact ⟨0,.init _⟩
  | snoc _ e ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.add h e⟩

theorem amount (h : Sized x d y) : Refine x y ∧ leaves y = leaves x + d := by
  induction h with
  | init => exact ⟨.refl _,rfl⟩
  | add _ e ih => exact ⟨ih.1.snoc e,by rw [more_leaf e,ih.2];omega⟩

theorem amount_iff : Sized x d y ↔ Refine x y ∧ leaves y = leaves x + d := by
  refine ⟨amount,?_⟩
  rintro ⟨h,e⟩
  obtain ⟨n,r⟩ := sizeOfRun (many_iff.mpr h)
  have f := (amount r).2
  have : n=d := by omega
  exact this ▸ r

inductive Shell where
  | boundary (seed : Tree) (debt : Nat)
  | leaf (level : Nat)
  | pair (a b : Shell)

def initial : Nat → Tree → Shell
  | 0, u => .boundary u 0
  | k+1, s => .leaf k
  | k+1, a ◁ b => .pair (initial k a) (initial k b)

def view : Shell → List (Option Bool)
  | .boundary _ _ => [none]
  | .leaf _ => [some false]
  | .pair x y => some true :: (view x ++ view y)

inductive Align : Nat → Shell → Tree → Prop
  | boundary {seed n t} : Sized seed n t → Align 0 (.boundary seed n) t
  | leaf k : Align (k+1) (.leaf k) s
  | pair {k l r u v} : Align k l u → Align k r v → Align (k+1) (.pair l r) (u ◁ v)

inductive Next : Nat → Shell → Shell → Prop
  | hidden (seed n) : Next 0 (.boundary seed n) (.boundary seed (n+1))
  | split k : Next (k+1) (.leaf k) (.pair (initial k s) (initial k s))
  | left {k u v} (r) : Next k u v → Next (k+1) (.pair u r) (.pair v r)
  | right {k u v} (l) : Next k u v → Next (k+1) (.pair l u) (.pair l v)

variable {u v : Shell} {k : Nat}

theorem aligned (k t) : Align k (initial k t) t := by
  induction k generalizing t with
  | zero => exact .boundary (.init _)
  | succ k ih => cases t with
    | s => exact .leaf _
    | app => exact .pair (ih _) (ih _)

theorem start_fixed (h : Align k (initial k x) y) : x=y := by
  induction k generalizing x y with
  | zero =>
    cases h with
    | boundary r => cases r; rfl
  | succ k ih => cases x with
    | s => cases h; rfl
    | app =>
      cases h with
      | pair l r => rw [ih l,ih r]

theorem same_view (a : Align k u x) : view u = cut k x := by
  induction a with
  | boundary | leaf => rfl
  | pair _ _ l r => simp only [view,cut,l,r]

theorem forward (a : Align k u x) (h : Split x y) :
    ∃ v, Next k u v ∧ Align k v y := by
  induction a generalizing y with
  | boundary r => exact ⟨_,.hidden _ _,.boundary (.add r h)⟩
  | leaf n =>
    cases h
    exact ⟨_,.split _,.pair (aligned _ _) (aligned _ _)⟩
  | pair l r ih jh =>
    cases h with
    | left _ e =>
      obtain ⟨_,p,m⟩ := ih e
      exact ⟨_,.left _ p,.pair m r⟩
    | right _ e =>
      obtain ⟨_,p,m⟩ := jh e
      exact ⟨_,.right _ p,.pair l m⟩

theorem backward (h : Next k u v) (a : Align k v y) :
    ∃ x, Align k u x ∧ Split x y := by
  induction h generalizing y with
  | hidden =>
    cases a with
    | boundary h => cases h with
      | add r e => exact ⟨_,.boundary r,e⟩
  | split =>
    cases a with
    | pair l r =>
      obtain rfl := start_fixed l
      obtain rfl := start_fixed r
      exact ⟨_,.leaf _,.root⟩
  | left _ _ ih =>
    cases a with
    | pair l r =>
      obtain ⟨_,p,m⟩ := ih l
      exact ⟨_,.pair p r,.left _ m⟩
  | right _ _ ih =>
    cases a with
    | pair l r =>
      obtain ⟨_,p,m⟩ := ih r
      exact ⟨_,.pair l p,.right _ m⟩

inductive Concrete (b : Nat) : Tree → Hist → Tree → Prop
  | finish (x : Tree) : Concrete b x [] x
  | move {x y z : Tree} {w : Hist} : Split x y → Concrete b y w z → Concrete b x (cut b x :: w) z

inductive Abstract (b : Nat) : Shell → Hist → Tree → Prop
  | finish {u : Shell} {x : Tree} : Align b u x → Abstract b u [] x
  | move {u v : Shell} {z : Tree} {w : Hist} : Next b u v → Abstract b v w z → Abstract b u (view u :: w) z

variable {h : Hist}

theorem abstract_of (c : Concrete k x h z) (a : Align k u x) :
    Abstract k u h z := by
  induction c generalizing u with
  | finish => exact .finish a
  | move e _ ih =>
    obtain ⟨_,p,m⟩ := forward a e
    rw [← same_view a]
    exact .move p (ih m)

theorem reconstruct (c : Abstract k u h z) :
    ∃ x, Align k u x ∧ Concrete k x h z := by
  induction c with
  | finish a => exact ⟨_,a,.finish _⟩
  | move e _ ih =>
    obtain ⟨_,p,m⟩ := ih
    obtain ⟨_,a,r⟩ := backward e p
    rw [same_view a]
    exact ⟨_,a,.move r m⟩

theorem exact_path : Concrete k x h z ↔ Abstract k (initial k x) h z := by
  refine ⟨fun c => abstract_of c (aligned _ _),?_⟩
  intro a
  obtain ⟨_,g,f⟩ := reconstruct a
  obtain rfl := start_fixed g
  exact f

end Pure.TwoReads
#print axioms Pure.TwoReads.amount_iff
#print axioms Pure.TwoReads.exact_path
