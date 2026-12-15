import Local
/-!
Two-way-infinite one-tape machine with left, stationary and right moves.
A configuration keeps finite nearest-first lists on either side. Moving
past either end reads a blank. Each step also records one new blank at
both ends, so the window grows as [-t, initialRight+t].
-/
namespace Pure

inductive Dir where
  | L | S | R
deriving DecidableEq, Repr

structure Action (A Q : Type) where
  move : Dir
  write : A
  state : Q

structure TM (A Q : Type) where
  blank : A
  rule : Q → A → Action A Q
  stop : Q → Bool

structure Tape (A Q : Type) where
  left : List A
  state : Q
  here : A
  right : List A

inductive Cell (A Q : Type) where
  | ink (a : A)
  | head (q : Q) (a : A)

namespace TM
open Cell
variable {A Q : Type} (T : TM A Q)

def rest (b : A) : List A → List A
  | [] => []
  | _ :: xs => xs ++ [b]

def advance (t : Tape A Q) : Tape A Q :=
  let d := T.rule t.state t.here
  let l := t.left
  let r := t.right
  let b := T.blank
  match d.move with
  | .L => ⟨rest b l, d.state, l.headD b, d.write :: (r ++ [b])⟩
  | .S => ⟨l ++ [b], d.state, d.write, r ++ [b]⟩
  | .R => ⟨d.write :: (l ++ [b]), d.state, r.headD b, rest b r⟩

/-- Terminal computation from a live state. -/
inductive Halts : Tape A Q → Tape A Q → Prop
  | last {t} : T.stop t.state = false → T.stop (T.advance t).state = true →
      Halts t (T.advance t)
  | more {t y} : T.stop t.state = false → Halts (T.advance t) y → Halts t y

def row (t : Tape A Q) :=
  t.left.reverse.map ink ++ head t.state t.here :: t.right.map ink

def ends : Cell A Q → Bool
  | ink _ => false
  | head q x => T.stop (T.rule q x).state

def branch (l c r : Cell A Q) : Cell A Q :=
  match c with
  | head q a =>
    let d := T.rule q a
    if d.move = .S then head d.state d.write else ink d.write
  | ink a =>
    match l,r with
    | head q x, _ =>
      let d := T.rule q x
      if d.move = .R then head d.state a else ink a
    | _, head q x =>
      let d := T.rule q x
      if d.move = .L then head d.state a else ink a
    | _, _ => ink a

def block : Local (Cell A Q) := ⟨ink T.blank, T.branch, T.ends⟩

theorem end_row (t : Tape A Q) : (row t).any T.block.final = T.stop (T.advance t).state := by
  have no (l : List A) : (l.map ink).any T.block.final = false := by
    induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons, List.any_cons, ih]; rfl
  rw [row, List.any_append, no, List.any_cons,no]
  unfold advance
  dsimp only
  cases (T.rule t.state t.here).move <;> simp [block,ends]

theorem scan_plain (l c : A) (r : List A) :
    T.block.scan (ink l) (ink c) (r.map ink) =
    ink c :: (r ++ [T.blank]).map ink := by
  induction r generalizing l c with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, Local.scan, ih]
    rfl

theorem scan_after (a : A) (q : Q) (x : A) (r : List A) :
    let d := T.rule q x
    T.block.scan (ink a) (head q x) (r.map ink) =
      (if d.move = .S then head d.state d.write else ink d.write) ::
      (if d.move = .R then head d.state (r.headD T.blank) else ink (r.headD T.blank)) ::
      (rest T.blank r).map ink := by
  cases r with
  | nil => rfl
  | cons h t =>
    dsimp only
    rw [List.map_cons, Local.scan]
    cases t with
    | nil => rfl
    | cons y ys =>
      rw [List.map_cons, Local.scan, T.scan_plain]
      rfl

theorem rest_snoc (l : List A) (x b : A) : rest b (l ++ [x]) = rest x l ++ [b] := by
  cases l <;> simp [rest]

theorem head_snoc (l : List A) (x b : A) : (l ++ [x]).headD b = l.headD x := by
  cases l <;> rfl

theorem scan_before (a b : A) (xs : List A) (q : Q) (x : A) (r : List (Cell A Q)) :
    let d := T.rule q x
    let l := xs.reverse
    T.block.scan (ink a) (ink b) (xs.map ink ++ head q x :: r) =
      (rest b l).reverse.map ink ++
      (if d.move = .L then head d.state (l.headD b) else ink (l.headD b)) ::
      T.block.scan (ink (l.headD b)) (head q x) r := by
  induction xs generalizing a b with
  | nil => rfl
  | cons c xs ih =>
    dsimp only
    rw [List.map_cons, List.cons_append, Local.scan,ih, List.reverse_cons, rest_snoc,
      head_snoc,List.reverse_append,List.map_append,List.append_assoc]
    rfl

theorem local_step (t : Tape A Q) : T.block.row (row t) = row (T.advance t) := by
  rcases t with ⟨l,q,x,r⟩
  change T.block.scan (ink T.blank) (ink T.blank)
    (l.reverse.map ink ++ head q x :: r.map ink) = _
  rw [T.scan_before,List.reverse_reverse, T.scan_after]
  simp only [advance]
  have decomp (xs : List A) : xs ++ [T.blank] =
      xs.headD T.blank :: rest T.blank xs := by cases xs <;> rfl
  cases (T.rule q x).move <;>
    simp [row,decomp l,decomp r]

end TM
end Pure
#print axioms Pure.TM.local_step
