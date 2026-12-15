import Blocks
/-!
Single-turn stack semantics on the three projected streams. A symbol of
the stack is an optional queue letter. The distinguished none symbol is
used once inside the stack and twice in each history stream.
-/
namespace Pure
variable {A Q : Type}

/-- Input framing W # O # R. -/
def frame3 (w o r : List A) : List (Option A) :=
  w.map some ++ none :: (o.map some ++ none :: r.map some)

namespace Lifo
variable {α : Type}
inductive Load : List α → List α → List α → Prop
  | done (s) : Load [] s s
  | more {a w s t} : Load w (a::s) t → Load (a::w) s t

inductive Pop : List α → List α → List α → Prop
  | done (s) : Pop [] s s
  | more {a w s t} : Pop w s t → Pop (a::w) (a::s) t

variable {w s t : List α}

theorem load_iff : Load w s t ↔ t = w.reverse ++ s := by
  induction w generalizing s with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · intro h; rw [h]; exact .done _
  | cons a w ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    constructor
    · intro h; cases h with | more g => exact ih.mp g
    · intro h; exact .more (ih.mpr h)

theorem pop_iff : Pop w s t ↔ s = w ++ t := by
  induction w generalizing s with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · intro h; rw [h]; exact .done _
  | cons a w ih =>
    constructor
    · intro h
      cases h with
      | more g => rw [ih.mp g,List.cons_append]
    · intro h
      rw [h,List.cons_append]
      exact .more (ih.mpr rfl)

theorem pop_append {l r : List α} :
    Pop (l ++ r) s t ↔ ∃ u, Pop l s u ∧ Pop r u t := by
  constructor
  · intro h
    rw [pop_iff,List.append_assoc] at h
    exact ⟨_,pop_iff.mpr h,pop_iff.mpr rfl⟩
  · rintro ⟨u,h,g⟩
    rw [pop_iff,pop_iff.mp h,pop_iff.mp g,List.append_assoc]

/-- In the second copy each incoming queue letter determines a new
control and one bounded block of pops. No new pushes occur. -/
inductive CheckFeed (M : Machine A Q) :
    Q → List A → List (Option A) → Q → List (Option A) → Prop
  | done (p s) : CheckFeed M p [] s p s
  | more {q a w p s u t} : M.stop q = false →
      Pop ((M.emit q a).map some) s u →
      CheckFeed M (M.next q a) w u p t → CheckFeed M q (a::w) s p t

variable {M : Machine A Q} {q p : Q} {l : List A} {x y : List (Option A)}

theorem feed_iff :
    CheckFeed M q l x p y ↔ ∃ z, M.Feed q l p z ∧ Pop (z.map some) x y := by
  constructor
  · intro h
    induction h with
    | done => exact ⟨[],.nil _,.done _⟩
    | more e g _ ih =>
      obtain ⟨z,f,d⟩ := ih
      exact ⟨_,.cons e f,by rw [List.map_append];exact pop_append.mpr ⟨_,g,d⟩⟩
  · rintro ⟨z,h,d⟩
    induction h generalizing x with
    | nil => rw [pop_iff,List.map_nil,List.nil_append] at d;subst x;exact .done _ _
    | cons e _ ih =>
      rw [List.map_append,pop_append] at d
      obtain ⟨u,a,b⟩ := d
      exact .more e a (ih b)

theorem split {l r : List A} {u v : List (Option A)}
    (h : l.map some ++ none :: u = r.map some ++ none :: v) : l = r ∧ u = v := by
  induction l generalizing r with
  | nil => cases r <;> simp_all
  | cons a l ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      simp only [List.map_cons,List.cons_append,List.cons.injEq,Option.some.injEq] at h
      obtain ⟨rfl,rfl⟩ := ih h.2
      exact ⟨by rw [h.1],rfl⟩

theorem letters {a b : List A} (h : a.map some = b.map some) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.map_cons,List.cons.injEq,Option.some.injEq] at h
      rw [h.1,ih h.2]

def stackWord (a b : List A) : List (Option A) := a.map some ++ none :: b.map some

theorem flip (a b : List A) :
    (stackWord a b).reverse = stackWord b.reverse a.reverse := by
  simp [stackWord,List.reverse_append,List.reverse_cons,List.map_reverse]

/-- The stack is loaded in order W O # R. After the turn, the input is
popped, followed by the emission chosen by W', then the separator and R'.
O' is parsed and skipped outside this definition. -/
def Pass (M : Machine A Q) (q0 : Q) (w o r i w' r' : List A) (p : Q) : Prop :=
  ∃ loaded afterInput afterFeed,
    Load (stackWord (w ++ o) r) [] loaded ∧
    Pop (i.map some) loaded afterInput ∧
    CheckFeed M q0 w' afterInput p afterFeed ∧
    Pop (none :: r'.map some) afterFeed [] ∧ M.stop p = true

theorem pass_iff {w o r i w' r' : List A} :
    Pass M q w o r i w' r' p ↔
    ∃ z, M.Feed q w' p z ∧ M.stop p = true ∧ r.reverse = i ++ z ∧ (w ++ o).reverse = r' := by
  constructor
  · rintro ⟨loaded,afterInput,afterFeed,g,e,h,f,last⟩
    obtain ⟨z,feed,pops⟩ := feed_iff.mp h
    have eq := (load_iff.mp g).symm
    rw [List.append_nil,flip,pop_iff.mp e,pop_iff.mp pops,pop_iff.mp f,List.append_nil,
      ← List.append_assoc,← List.map_append] at eq
    obtain ⟨d,b⟩ := split eq
    exact ⟨_,feed,last,d,letters b⟩
  · rintro ⟨z,feed,last,d,b⟩
    refine ⟨_,_,_,load_iff.mpr ?_,pop_iff.mpr rfl,feed_iff.mpr ⟨_,feed,pop_iff.mpr rfl⟩,
      pop_iff.mpr rfl,last⟩
    rw [flip,d,b]; simp [stackWord]

end Lifo

theorem frame3_unique {w o r w' o' r' : List A} (h : frame3 w o r = frame3 w' o' r') :
    w = w' ∧ o = o' ∧ r = r' := by
  obtain ⟨a,b⟩ := Lifo.split h
  obtain ⟨c,d⟩ := Lifo.split b
  exact ⟨a,c,Lifo.letters d⟩


/-- On the first bit channel the parser loads W O # R and streams out O.
On the middle channel it reads input letters. On the second history it
reads W' to drive the queue transitions, skips O' and checks R'. No
equality of the two history channels occurs in this definition. -/
def CheckStack (M : Machine A Q) (B : Block (Option A)) (q0 : Q)
    (l mid r : List Bool) (p : Q) (o : List A) : Prop :=
  ∃ w tail i w' o' tail',
    B.code.parse l = some (frame3 w o tail) ∧
    B.code.parse mid = some (i.map some) ∧
    B.code.parse r = some (frame3 w' o' tail') ∧
    Lifo.Pass M q0 w o tail i w' tail' p

/-- The pure S root contraction supplies the common argument on the two
outside channels. This diagonal of the single-turn test is exact. -/
theorem stack_iff (M : Machine A Q) (B : Block (Option A))
    {q0 : Q} {i : List A} {p : Q} {o : List A} (hi : i ≠ []) :
    (∃ w, CheckStack M B q0 w (B.code.bits (i.map some)) w p o) ↔
    M.Exec q0 i p o ∧ M.stop p = true := by
  rw [M.exec_iff hi]
  constructor
  · rintro ⟨_,w,r,j,w',o',r',hw,hj,hw',h⟩
    rw [B.code.ok] at hj
    obtain rfl := Lifo.letters (Option.some.inj hj)
    obtain ⟨rfl,rfl,rfl⟩ := frame3_unique (Option.some.inj (hw.symm.trans hw'))
    obtain ⟨z,hz,stop,eq,rev⟩ := Lifo.pass_iff.mp h
    rw [← rev,List.reverse_reverse] at eq
    exact ⟨⟨_,_,hz,eq.symm⟩,stop⟩
  · rintro ⟨⟨w,z,hz,eq⟩,stop⟩
    let r := (w ++ o).reverse
    exact ⟨B.code.bits (frame3 w o r),w,r,i,w,o,r,B.code.ok _,B.code.ok _,
      B.code.ok _,Lifo.pass_iff.mpr ⟨_,hz,stop,by rw [eq]; exact List.reverse_reverse _,rfl⟩⟩

end Pure
#print axioms Pure.Lifo.pass_iff
#print axioms Pure.stack_iff
