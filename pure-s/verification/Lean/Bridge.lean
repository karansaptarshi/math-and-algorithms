import Tape
namespace Pure.TM
open Local
variable {A Q : Type} (T : TM A Q)

theorem encode_run {t y} (h : T.Halts t y) : T.block.Last (row t) (row y) := by
  induction h with
  | last _ f =>
    rw [← T.local_step]
    exact .finish ((T.end_row _).trans f)
  | @more t _ _ g ih =>
    have hf : T.stop (T.advance t).state = false := by cases g <;> assumption
    exact .next ((T.end_row _).trans hf) (by rw [T.local_step];exact ih)

theorem decode_run {x z} (h : T.block.Last x z) (t : Tape A Q)
    (eq : x = row t) (start : T.stop t.state = false) :
    ∃ y, T.Halts t y ∧ z = row y := by
  induction h generalizing t with
  | @finish x e =>
    subst x
    rw [T.end_row] at e
    exact ⟨_,.last start e,T.local_step _⟩
  | @next x _ e _ ih =>
    subst x
    rw [T.end_row] at e
    obtain ⟨y,g,out⟩ := ih _ (T.local_step t) e
    exact ⟨y,.more start g,out⟩

def input (t : Tape A Q) := frame (row t)

def Observes (C : Code (Option (Cell A Q))) (t : Tape A Q) (o : List (Option (Cell A Q))) :=
  Accept T.block.fifo C T.block.initial (input t) State.halt o

theorem correct (C : Code (Option (Cell A Q))) {t} (start : T.stop t.state = false) (o) :
    T.Observes C t o ↔ ∃ y, T.Halts t y ∧ o = input y := by
  rw [Observes,input,Local.exact_run]
  constructor
  · rintro ⟨w,h,rfl⟩
    obtain ⟨y,g,rfl⟩ := T.decode_run h t rfl start
    exact ⟨_,g,rfl⟩
  · rintro ⟨y,g,rfl⟩
    exact ⟨_,T.encode_run g,rfl⟩

theorem existence (C : Code (Option (Cell A Q))) {t} (start : T.stop t.state = false) :
    (∃ o, T.Observes C t o) ↔ ∃ y, T.Halts t y := by
  constructor
  · rintro ⟨o,h⟩
    obtain ⟨y,g,_⟩ := (T.correct C start o).mp h
    exact ⟨y,g⟩
  · rintro ⟨y,g⟩
    exact ⟨_,(T.correct C start _).mpr ⟨y,g,rfl⟩⟩

end Pure.TM
#print axioms Pure.TM.correct
#print axioms Pure.TM.existence
