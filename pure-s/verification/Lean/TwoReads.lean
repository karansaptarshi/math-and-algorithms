import SingleCounter

/-!
The lower-bound edge sees one bounded view and one raw word.
The final theorem proves the two-full-word converse for leaf expansion,
with separate syntactic parsers. No equality test occurs in the observer.
-/
namespace Pure.TwoReads
open Tree

def cut : Nat → Tree → List (Option Bool)
  | 0, _ => [none]
  | _+1, s => [some false]
  | b+1, x ◁ y => some true :: (cut b x ++ cut b y)

def oldBit (v : List (Option Bool)) := v.take 3 = hdr.map some

theorem cut_three (x) : oldBit (cut 3 x) ↔ lit x := by
  cases x with
  | s => simp [oldBit,cut,lit,flat,hdr]
  | app a b =>
    cases a with
    | s => simp [oldBit,cut,lit,flat,hdr]
    | app u v => cases u <;> simp [oldBit,cut,lit,flat,hdr]

theorem one_full {Q : Type} (M : Counter Q) (q : Q) (n o : Nat) (p : Q) :
    (∃ u v, Run (send (List.replicate n true)) u ∧ ¬ oldBit (cut 3 u) ∧
        Step u v ∧ lit v ∧ RawCounter M q (flat v) p o) ↔
      M.Exec q 0 n p 0 o ∧ M.instr p = .halt := by
  rw [← one_counter]
  constructor
  · rintro ⟨u,v,r,h,k,j,b⟩
    exact ⟨v,edge.mpr ⟨u,r,fun l => h ((cut_three _).mpr l),k,j⟩,b⟩
  · rintro ⟨v,e,b⟩
    obtain ⟨u,r,h,k,j⟩ := edge.mp e
    exact ⟨u,v,r,fun l => h ((cut_three _).mp l),k,j,b⟩

inductive Split : Tree → Tree → Prop
  | root : Split s (s ◁ s)
  | left {t u} (a : Tree) : Split t u → Split (t ◁ a) (u ◁ a)
  | right {t u} (a : Tree) : Split t u → Split (a ◁ t) (a ◁ u)

inductive Many : Tree → Tree → Prop
  | refl (t) : Many t t
  | snoc {x y z} : Many x y → Split y z → Many x z

def Refine : Tree → Tree → Prop
  | s, _ => True
  | _ ◁ _, s => False
  | a ◁ b, u ◁ v => Refine a u ∧ Refine b v

variable {t u v : Tree}

theorem Refine.refl (x) : Refine x x := by
  induction x <;> simp [Refine, *]

theorem Refine.snoc (a : Refine t u) (b : Split u v) : Refine t v := by
  induction b generalizing t with
  | root => cases t <;> simp_all [Refine]
  | left _ _ ih =>
    cases t with
    | s => trivial
    | app => exact ⟨ih a.1,a.2⟩
  | right _ _ ih =>
    cases t with
    | s => trivial
    | app => exact ⟨a.1,ih a.2⟩

theorem Many.refines (a : Many t u) : Refine t u := by
  induction a with
  | refl => exact .refl _
  | snoc _ e ih => exact ih.snoc e

theorem Many.trans (a : Many t u) (b : Many u v) : Many t v := by
  induction b with
  | refl => exact a
  | snoc _ h ih => exact .snoc ih h

theorem Many.pair {x y} (a : Many t u) (b : Many x y) : Many (t ◁ x) (u ◁ y) := by
  induction b with
  | refl =>
    induction a with
    | refl => exact .refl _
    | snoc _ h ih => exact .snoc ih (.left _ h)
  | snoc _ h ih => exact .snoc ih (.right _ h)

theorem all (x : Tree) : Many s x := by
  induction x with
  | s => exact .refl _
  | app _ _ l r => exact Many.trans (.snoc (.refl _) .root) (l.pair r)

theorem many_iff : Many t u ↔ Refine t u := by
  refine ⟨Many.refines,?_⟩
  induction t generalizing u with
  | s => exact fun _ => all _
  | app a b l r =>
    cases u with
    | s => exact fun h => False.elim h
    | app => exact fun h => (l h.1).pair (r h.2)

def label : Nat → Tree
  | 0 => s ◁ s ◁ s
  | n+1 => s ◁ label n

theorem antichain {n m} (h : Refine (label n) (label m)) : n = m := by
  induction n generalizing m with
  | zero => cases m with
    | zero => rfl
    | succ => exact False.elim h.1
  | succ n ih => cases m with
    | zero =>
      cases n <;> simp [Refine,label] at h
    | succ => exact congrArg Nat.succ (ih h.2)

def letter : Bool → Tree
  | false => s ◁ s ◁ s
  | true => s ◁ (s ◁ s)

def word : List Bool → Tree
  | [] => s
  | b::w => letter b ◁ word w

theorem word_inj {w z} (h : word w = word z) : w = z := by
  induction w generalizing z with
  | nil => cases z <;> simp_all [word]
  | cons b w ih =>
    cases z with
    | nil => cases h
    | cons c z =>
      obtain ⟨l,r⟩ := Tree.app.inj h
      have k : b = c := by cases b <;> cases c <;> first | rfl | cases l
      rw [k, ih r]

def source (n) := label n ◁ (s ◁ s)
def before (n w) := label n ◁ (word w ◁ s)
def after (n w) := label n ◁ (word w ◁ (s ◁ s))

theorem only_split {j k w z} (h : Split (before j w) (after k z)) :
    j = k ∧ w = z := by
  unfold before after at h
  generalize a : label j = l at h
  generalize b : label k = r at h
  generalize c : word w = x at h
  generalize d : word z = y at h
  cases h with
  | right _ e =>
    cases e with
    | right =>
      exact ⟨antichain (by rw [a,b]; exact .refl _),word_inj (c.trans d.symm)⟩

theorem tracks {n j k w z} :
    Many (source n) (before j w) ∧ Split (before j w) (after k z) ↔
      n = j ∧ j = k ∧ w = z := by
  constructor
  · rintro ⟨h,a⟩
    exact ⟨antichain h.refines.1,only_split a⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨Many.pair (.refl _) ((all (word w)).pair (.refl _)),.right _ (.right _ .root)⟩

theorem flat_inj (h : flat t = flat u) : t = u :=
  (delimit (a := t) (b := u) (l := []) (r := []) (by simpa using h)).1

variable {Q : Type} (M : Counter Q) (q : Q)

def accept (a b : List Bool) (p : Q) (o : Nat) :=
  ∃ j k w z, a = flat (before j w) ∧ b = flat (after k z) ∧
    M.scan false q j w = some (p,0) ∧ M.scan true q 0 z = some (p,o) ∧ M.instr p = .halt

theorem two_full (n o : Nat) (p : Q) :
    (∃ x y, Many (source n) x ∧ Split x y ∧ accept M q (flat x) (flat y) p o) ↔
    M.Exec q n 0 p 0 o ∧ M.instr p = .halt := by
  constructor
  · rintro ⟨x,y,r,e,j,k,w,z,f,g,h,l,t⟩
    obtain rfl := flat_inj f
    obtain rfl := flat_inj g
    obtain ⟨rfl,rfl,rfl⟩ := tracks.mp ⟨r,e⟩
    exact ⟨(M.trace_sound h l).2,t⟩
  · rintro ⟨h,e⟩
    obtain ⟨w,a,b⟩ := M.trace_exists h
    obtain ⟨r,f⟩ := (tracks (n:=n) (j:=n) (k:=n) (w:=w) (z:=w)).mpr ⟨rfl,rfl,rfl⟩
    exact ⟨_,_,r,f,n,n,w,w,rfl,rfl,a,b,e⟩

end Pure.TwoReads

#print axioms Pure.TwoReads.one_full
#print axioms Pure.TwoReads.many_iff
#print axioms Pure.TwoReads.tracks
#print axioms Pure.TwoReads.two_full
