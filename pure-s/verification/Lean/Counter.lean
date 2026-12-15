import Blocks
/-!
A single-counter checker for the history of a two-counter machine.
False indexes the first counter and true the second. A trace uses
false for increment or a zero branch, true for a positive decrement.
There is no trace symbol for halt.
-/
namespace Pure

inductive Op (Q : Type) where
  | inc (reg : Bool) (next : Q)
  | dec (reg : Bool) (zero pos : Q)
  | halt

structure Counter (Q : Type) where
  instr : Q → Op Q

variable {Q : Type} (M : Counter Q)

namespace Counter

/-- Ordinary finite execution, with no trace or observer input. -/
inductive Exec : Q → Nat → Nat → Q → Nat → Nat → Prop
  | done (q a b) : Exec q a b q a b
  | inc0 {q t a b p c d} : M.instr q = .inc false t →
      Exec t (a+1) b p c d → Exec q a b p c d
  | inc1 {q t a b p c d} : M.instr q = .inc true t →
      Exec t a (b+1) p c d → Exec q a b p c d
  | zero0 {q z t b p c d} : M.instr q = .dec false z t →
      Exec z 0 b p c d → Exec q 0 b p c d
  | zero1 {q z t a p c d} : M.instr q = .dec true z t →
      Exec z a 0 p c d → Exec q a 0 p c d
  | pos0 {q z t a b p c d} : M.instr q = .dec false z t →
      Exec t a b p c d → Exec q (a+1) b p c d
  | pos1 {q z t a b p c d} : M.instr q = .dec true z t →
      Exec t a b p c d → Exec q a (b+1) p c d

/-- The deterministic control carries one counter. On an instruction
for the absent register it checks the instruction kind and follows the
branch bit, with no register update. -/
def scan (reg : Bool) (q : Q) (v : Nat) : List Bool → Option (Q × Nat)
  | [] => some (q,v)
  | bit :: w =>
    match M.instr q with
    | .halt => none
    | .inc r t =>
      if bit then none else scan reg t (if reg = r then v+1 else v) w
    | .dec r z t =>
      if reg = r then
        match v,bit with
        | 0,false => scan reg z 0 w
        | n+1,true => scan reg t n w
        | _,_ => none
      else scan reg (if bit then t else z) v w

variable {q p p' : Q} {a b c d : Nat} {w : List Bool}

theorem trace_exists (h : M.Exec q a b p c d) :
    ∃ w, M.scan false q a w = some (p,c) ∧ M.scan true q b w = some (p,d) := by
  induction h with
  | done => exact ⟨[],rfl,rfl⟩
  | inc0 e _ ih | inc1 e _ ih | zero0 e _ ih | zero1 e _ ih =>
    obtain ⟨w,h,g⟩ := ih
    exact ⟨false :: w,by simp [scan,e,h],by simp [scan,e,g]⟩
  | pos0 e _ ih | pos1 e _ ih =>
    obtain ⟨w,h,g⟩ := ih
    exact ⟨true :: w,by simp [scan,e,h],by simp [scan,e,g]⟩

/-- Agreement is forced by the two scans of one word. In particular
the terminal controls need not be compared by the observer. -/
theorem trace_sound (h : M.scan false q a w = some (p,c))
    (g : M.scan true q b w = some (p',d)) : p = p' ∧ M.Exec q a b p c d := by
  induction w generalizing q a b with
  | nil =>
    simp [scan] at h g
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨rfl,rfl⟩ := g
    exact ⟨rfl,.done _ _ _⟩
  | cons bit w ih =>
    cases e : M.instr q with
    | halt => simp [scan,e] at h
    | inc reg t =>
      cases bit with
      | true => simp [scan,e] at h
      | false =>
        cases reg <;> simp [scan,e] at h g
        · obtain ⟨eq,r⟩ := ih h g
          exact ⟨eq,.inc0 e r⟩
        · obtain ⟨eq,r⟩ := ih h g
          exact ⟨eq,.inc1 e r⟩
    | dec reg z t =>
      cases reg with
      | false =>
        cases a <;> cases bit <;> simp [scan,e] at h g
        · obtain ⟨eq,r⟩ := ih h g
          exact ⟨eq,.zero0 e r⟩
        · obtain ⟨eq,r⟩ := ih h g
          exact ⟨eq,.pos0 e r⟩
      | true =>
        cases b <;> cases bit <;> simp [scan,e] at h g
        · obtain ⟨eq,r⟩ := ih h g
          exact ⟨eq,.zero1 e r⟩
        · obtain ⟨eq,r⟩ := ih h g
          exact ⟨eq,.pos1 e r⟩

end Counter

/-- The first phase starts at zero and must terminate at zero. The middle
field increments once per unary letter. The final phase leaves the output
on the same counter. The three channels are independent here. -/
def CheckCounter (q0 : Q) (l mid r : List Bool) (p : Q) (o : Nat) : Prop :=
  M.scan false q0 0 l = some (p,0) ∧
  mid = List.replicate mid.length true ∧
  M.scan true q0 mid.length r = some (p,o) ∧ M.instr p = .halt

theorem counter_iff {q0 : Q} {n : Nat} {p : Q} {o : Nat} :
    (∃ w, CheckCounter M q0 w (List.replicate n true) w p o) ↔
      M.Exec q0 0 n p 0 o ∧ M.instr p = .halt := by
  simp only [CheckCounter,List.length_replicate,true_and]
  constructor
  · rintro ⟨_,h,g,e⟩
    exact ⟨(M.trace_sound h g).2,e⟩
  · rintro ⟨h,e⟩
    obtain ⟨w,f,g⟩ := M.trace_exists h
    exact ⟨w,f,g,e⟩

end Pure
#print axioms Pure.counter_iff

namespace Pure
variable {Q : Type} (M : Counter Q)

namespace Counter
variable {a b c d c' d' : Nat} {q p p' : Q} {w u : List Bool}

/-- A halting execution has just one branch word. This says nothing
about uniqueness of the pure S paths that print that word. -/
theorem trace_unique
    (h : M.scan false q a w = some (p,c)) (g : M.scan true q b w = some (p,d))
    (e : M.instr p = .halt)
    (h' : M.scan false q a u = some (p',c')) (g' : M.scan true q b u = some (p',d'))
    (e' : M.instr p' = .halt) : w = u := by
  induction w generalizing q a b u with
  | nil =>
    simp [scan] at h
    obtain ⟨rfl,_⟩ := h
    cases u with
    | nil => rfl
    | cons => simp [scan,e] at h'
  | cons bit w ih =>
    cases u with
    | nil =>
      simp [scan] at h'
      obtain ⟨rfl,_⟩ := h'
      simp [scan,e'] at h
    | cons y u =>
      cases op : M.instr q with
      | halt => simp [scan,op] at h
      | inc r t =>
        cases r <;> cases bit <;> cases y <;>
          simp [scan,op] at h g h' g' <;> exact congrArg (_ :: ·) (ih h g h' g')
      | dec r z t =>
        cases r with
        | false =>
          cases a <;> cases bit <;> cases y <;>
            simp [scan,op] at h g h' g' <;> exact congrArg (_ :: ·) (ih h g h' g')
        | true =>
          cases b <;> cases bit <;> cases y <;>
            simp [scan,op] at h g h' g' <;> exact congrArg (_ :: ·) (ih h g h' g')
end Counter

theorem counter_unique {q0 p p' : Q} {n o o' : Nat} {w u : List Bool}
    (h : CheckCounter M q0 w (List.replicate n true) w p o)
    (g : CheckCounter M q0 u (List.replicate n true) u p' o') :
    w = u ∧ p = p' ∧ o = o' := by
  have eq := M.trace_unique h.1 h.2.2.1 h.2.2.2 g.1 g.2.2.1 g.2.2.2
  subst u
  exact ⟨rfl, Prod.mk.inj (Option.some.inj (h.2.2.1.symm.trans g.2.2.1))⟩

end Pure
#print axioms Pure.counter_unique

namespace Pure.Counter
variable {Q : Type} (M : Counter Q) {q p : Q} {a b c d : Nat}

/-- Add a terminal control bit. At the original halt the machine repeatedly
decrements its first counter until the zero branch sets the terminal bit.
The second counter and original terminal control are retained. -/
def wipe : Counter (Q × Bool) where
  instr
    | (_,true) => .halt
    | (s,false) =>
      match M.instr s with
      | .halt => .dec false (s,true) (s,false)
      | .inc r t => .inc r (t,false)
      | .dec r z t => .dec r (z,false) (t,false)

theorem wipe_end (h : M.instr p = .halt) (a d) :
    M.wipe.Exec (p,false) a d (p,true) 0 d := by
  induction a with
  | zero => exact .zero0 (t := (p,false)) (by simp [wipe,h]) (.done _ _ _)
  | succ _ ih => exact .pos0 (z := (p,true)) (by simp [wipe,h]) ih

theorem wipe_lift (h : M.Exec q a b p c d) (e : M.instr p = .halt) :
    M.wipe.Exec (q,false) a b (p,true) 0 d := by
  induction h with
  | done => exact M.wipe_end e _ _
  | inc0 f _ ih => exact .inc0 (by simp [wipe,f]) (ih e)
  | inc1 f _ ih => exact .inc1 (by simp [wipe,f]) (ih e)
  | @zero0 _ _ t _ _ _ _ f _ ih => exact .zero0 (t := (t,false)) (by simp [wipe,f]) (ih e)
  | @zero1 _ _ t _ _ _ _ f _ ih => exact .zero1 (t := (t,false)) (by simp [wipe,f]) (ih e)
  | @pos0 _ z _ _ _ _ _ _ f _ ih => exact .pos0 (z := (z,false)) (by simp [wipe,f]) (ih e)
  | @pos1 _ z _ _ _ _ _ _ f _ ih => exact .pos1 (z := (z,false)) (by simp [wipe,f]) (ih e)

theorem exec_at_halt (h : M.Exec q a b p c d) (e : M.instr q = .halt) :
    q = p ∧ a = c ∧ b = d := by
  cases h with
  | done => exact ⟨rfl,rfl,rfl⟩
  | inc0 f | inc1 f | zero0 f | zero1 f | pos0 f | pos1 f => simp [e] at f

theorem wipe_project {s t : Q × Bool} (h : M.wipe.Exec s a b t c d)
    (hs : s.2 = false) (ht : t.2 = true) :
    ∃ n, M.Exec s.1 a b t.1 n d ∧ M.instr t.1 = .halt := by
  induction h with
  | done => rw [hs] at ht;contradiction
  | @inc0 q t a b p c d f _ ih =>
    obtain ⟨q,u⟩ := q
    change u = false at hs
    subst u
    cases e : M.instr q <;> simp [wipe,e] at f
    obtain ⟨rfl,rfl⟩ := f
    obtain ⟨n,g,l⟩ := ih rfl ht
    exact ⟨n,.inc0 e g,l⟩
  | @inc1 q t a b p c d f _ ih =>
    obtain ⟨q,u⟩ := q
    change u = false at hs
    subst u
    cases e : M.instr q <;> simp [wipe,e] at f
    obtain ⟨rfl,rfl⟩ := f
    obtain ⟨n,g,l⟩ := ih rfl ht
    exact ⟨n,.inc1 e g,l⟩
  | @zero1 q z t a p c d f _ ih =>
    obtain ⟨q,u⟩ := q
    change u = false at hs
    subst u
    cases e : M.instr q <;> simp [wipe,e] at f
    obtain ⟨rfl,rfl,rfl⟩ := f
    obtain ⟨n,g,l⟩ := ih rfl ht
    exact ⟨n,.zero1 e g,l⟩
  | @pos1 q z t a b p c d f _ ih =>
    obtain ⟨q,u⟩ := q
    change u = false at hs
    subst u
    cases e : M.instr q <;> simp [wipe,e] at f
    obtain ⟨rfl,rfl,rfl⟩ := f
    obtain ⟨n,g,l⟩ := ih rfl ht
    exact ⟨n,.pos1 e g,l⟩
  | @zero0 q z t b p c d f tail ih =>
    obtain ⟨q,u⟩ := q
    change u = false at hs
    subst u
    cases e : M.instr q <;> simp [wipe,e] at f
    · obtain ⟨rfl,rfl,rfl⟩ := f
      obtain ⟨n,g,l⟩ := ih rfl ht
      exact ⟨n,.zero0 e g,l⟩
    · obtain ⟨rfl,rfl⟩ := f
      obtain ⟨rfl,rfl,rfl⟩ := M.wipe.exec_at_halt tail rfl
      exact ⟨0,.done _ _ _,e⟩
  | @pos0 q z t a b p c d f _ ih =>
    obtain ⟨q,u⟩ := q
    change u = false at hs
    subst u
    cases e : M.instr q <;> simp [wipe,e] at f
    · obtain ⟨rfl,rfl,rfl⟩ := f
      obtain ⟨n,g,l⟩ := ih rfl ht
      exact ⟨n,.pos0 e g,l⟩
    · obtain ⟨rfl,rfl⟩ := f
      obtain ⟨n,g,l⟩ := ih rfl ht
      obtain ⟨eq,_,rfl⟩ := M.exec_at_halt g e
      change q = p.1 at eq
      exact ⟨a+1,by rw [← eq];exact .done _ _ _,l⟩

theorem wipe_iff : M.wipe.Exec (q,false) a b (p,true) 0 d ↔
    ∃ n, M.Exec q a b p n d ∧ M.instr p = .halt := by
  constructor
  · intro h; exact M.wipe_project h rfl rfl
  · rintro ⟨n,h,e⟩; exact M.wipe_lift h e

theorem check_wipe_iff :
    (∃ w, CheckCounter M.wipe (q,false) w (List.replicate b true) w (p,true) d) ↔
    ∃ n, M.Exec q 0 b p n d ∧ M.instr p = .halt := by
  rw [counter_iff,M.wipe_iff]
  exact and_iff_left rfl

end Pure.Counter
#print axioms Pure.Counter.check_wipe_iff
