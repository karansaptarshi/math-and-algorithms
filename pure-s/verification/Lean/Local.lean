import Fifo
/-!
A fixed, radius-one cellular update on a finite row with a blank cell
adjoined on each side at every generation. A queue compiles this rule
with outputs of lengths one and three. It never tests for emptiness.
-/
namespace Pure
namespace Machine
variable {A Q : Type} (M : Machine A Q)

inductive Path : Nat → Q → List A → Q → List A → Prop
  | done (q y) : Path 0 q y q y
  | more {n q x y p o} : M.stop q = false →
      Path n (M.next q x) (y ++ M.emit q x) p o → Path (n+1) q (x :: y) p o

theorem path_iff {q i p o} : M.Exec q i p o ↔ ∃ n, M.Path n q i p o := by
  constructor
  · intro h
    induction h with
    | done => exact ⟨0,.done _ _⟩
    | more e _ ih =>
      obtain ⟨n,f⟩ := ih
      exact ⟨n+1,.more e f⟩
  · rintro ⟨_,h⟩
    induction h with
    | done => exact .done _ _
    | more e _ ih => exact .more e ih

theorem strip {q i r y p o n} (pre : M.Exec q i r y) (run : M.Path n q i p o)
    (s : M.stop p = true) : ∃ m, m ≤ n ∧ M.Path m r y p o := by
  induction pre generalizing n with
  | done => exact ⟨_,Nat.le_refl _,run⟩
  | more e _ ih =>
    cases run with
    | done => simp [e] at s
    | more _ h =>
      obtain ⟨m,l,f⟩ := ih h
      exact ⟨m,by omega,f⟩

theorem strip_positive {q i r y p o n} (pre : M.Exec q i r y) (run : M.Path n q i p o)
    (s : M.stop p = true) (advance : r ≠ q ∨ y ≠ i) : ∃ m, m < n ∧ M.Path m r y p o := by
  cases pre with
  | done => simp at advance
  | more e a =>
    cases run with
    | done => simp [e] at s
    | more _ h =>
      obtain ⟨m,l,f⟩ := M.strip a h s
      exact ⟨_,by omega,f⟩
end Machine

structure Local (A : Type) where
  blank : A
  cell : A → A → A → A
  final : A → Bool

namespace Local
variable {A : Type} (R : Local A)

inductive State (X : Type) where
  | busy (l c : X) (flag : Bool)
  | halt
open State

def initial := busy R.blank R.blank false

def fifo : Machine (Option A) (State A) where
  next
    | busy l c f, some x => busy c x (f || R.final x)
    | busy _ _ f, none => if f then halt else R.initial
    | halt, _ => halt
  emit
    | busy l c _, some x => [some (R.cell l c x)]
    | busy l c _, none =>
      [some (R.cell l c R.blank), some (R.cell c R.blank R.blank), none]
    | halt, _ => [none]
  live := by rintro (_|_) (_|_) <;> simp
  stop
    | busy .. => false
    | halt => true

def scan (l c : A) : List A → List A
  | [] => [R.cell l c R.blank, R.cell c R.blank R.blank]
  | x::xs => R.cell l c x :: scan c x xs

def row (w : List A) := R.scan R.blank R.blank w

def frame (w : List A) : List (Option A) := w.map some ++ [none]

theorem frame_ne (w : List A) : frame w ≠ [] := by simp [frame]

theorem scan_length (l c w) : (R.scan l c w).length = w.length + 2 := by
  induction w generalizing l c with
  | nil => rfl
  | cons _ _ ih => simp [scan,ih]

theorem sweep (l c f w t) :
    R.fifo.Exec (busy l c f) (frame w ++ t)
      (if f || w.any R.final then halt else R.initial) (t ++ frame (R.scan l c w)) := by
  induction w generalizing l c f t with
  | nil =>
    simpa [fifo,initial,frame,scan] using
      (show R.fifo.Exec (busy l c f) (none :: t) (R.fifo.next (busy l c f) none)
        (t ++ R.fifo.emit (busy l c f) none) from .more rfl (.done _ _))
  | cons x xs ih =>
    have run := ih c x (f || R.final x) (t ++ [some (R.cell l c x)])
    rw [List.any_cons, ← Bool.or_assoc]
    unfold frame
    rw [List.map_cons,List.cons_append,List.cons_append]
    apply Machine.Exec.more rfl
    simpa only [fifo,scan,frame,List.map_cons,List.cons_append,List.append_assoc,
      List.nil_append] using run

def endState (w : List A) : State A := if w.any R.final then halt else R.initial

theorem one_row (w : List A) :
    R.fifo.Exec R.initial (frame w) (R.endState w) (frame (R.row w)) := by
  simpa [endState, row, initial] using R.sweep R.blank R.blank false w []

inductive Last : List A → List A → Prop
  | finish {w} : w.any R.final = true → Last w (R.row w)
  | next {w y} : w.any R.final = false → Last (R.row w) y → Last w y

theorem complete {w y} (h : R.Last w y) :
    R.fifo.Exec R.initial (frame w) halt (frame y) := by
  induction h with
  | @finish w e => simpa [endState,e] using R.one_row w
  | @next w y e _ ih =>
    exact Machine.Exec.trans _ (by simpa [endState,e] using R.one_row w) ih

theorem sound {n w o} (h : R.fifo.Path n R.initial (frame w) halt o) :
    ∃ y, R.Last w y ∧ o = frame y := by
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    have longer : frame (R.row w) ≠ frame w := by
      intro e
      have l := congrArg List.length e
      simp [frame,row,scan_length] at l
    obtain ⟨m,lt,g⟩ := R.fifo.strip_positive (R.one_row w) h rfl (.inr longer)
    unfold endState at g
    cases e : w.any R.final with
    | true =>
      rw [e] at g
      simp only [ite_true] at g
      have eq := R.fifo.deterministic (R.fifo.path_iff.mpr ⟨_,g⟩)
        (.done _ _) rfl rfl
      exact ⟨_,.finish e,eq.2⟩
    | false =>
      rw [e] at g
      simp only [Bool.false_eq_true,ite_false] at g
      obtain ⟨y,d,j⟩ := ih m lt g
      exact ⟨_,.next e d,j⟩

theorem exact_run (C : Code (Option A)) (w o) :
    Accept R.fifo C R.initial (frame w) halt o ↔ ∃ y, R.Last w y ∧ o = frame y := by
  rw [simulation _ _ (frame_ne w), R.fifo.path_iff]
  constructor
  · rintro ⟨⟨_,h⟩,_⟩; exact R.sound h
  · rintro ⟨y,h,rfl⟩
    exact ⟨R.fifo.path_iff.mp (R.complete h),rfl⟩
end Local
end Pure
#print axioms Pure.Local.exact_run
