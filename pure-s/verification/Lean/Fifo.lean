import Copy
/-!
A nonshrinking single-ended queue with finite control can be checked
by comparing disjoint streams. The test does not store a queue.
-/
namespace Pure
structure Machine (A Q : Type) where
  next : Q → A → Q
  emit : Q → A → List A
  live : ∀ q a, emit q a ≠ []
  stop : Q → Bool

variable {A Q : Type} (M : Machine A Q)
namespace Machine
/-- Ordinary queue semantics. -/
inductive Exec : Q → List A → Q → List A → Prop
  | done (q y) : Exec q y q y
  | more {q x y p o} : M.stop q = false →
      Exec (M.next q x) (y ++ M.emit q x) p o → Exec q (x :: y) p o

/-- A sequential transducer driven only by its input tape. -/
inductive Feed : Q → List A → Q → List A → Prop
  | nil (q) : Feed q [] q []
  | cons {q x y p z} : M.stop q = false → Feed (M.next q x) y p z →
      Feed q (x :: y) p (M.emit q x ++ z)

/-- Equality of streams alone forces the queue semantics. No test of
    prefix lengths is needed because the queue cannot become empty. -/
theorem exec_iff {q i p o} (hi : i ≠ []) :
    M.Exec q i p o ↔ ∃ w z, M.Feed q w p z ∧ i ++ z = w ++ o := by
  constructor
  · intro h
    induction h with
    | done => exact ⟨[],[],.nil _,by simp⟩
    | @more q x y p o h _ ih =>
      obtain ⟨w,z,g,e⟩ := ih (by simp [M.live])
      refine ⟨x :: w, _, .cons h g, ?_⟩
      simpa only [List.cons_append,List.cons.injEq,true_and,List.append_assoc] using e
  · rintro ⟨w,z,h,e⟩
    induction h generalizing i with
    | nil => simp at e; subst i; exact .done _ _
    | @cons q x y p z h _ ih =>
      cases i with
      | nil => exact (hi rfl).elim
      | cons x' t =>
        simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨rfl,e⟩ := e
        exact .more h (ih (by simp [M.live]) (by rw [List.append_assoc,e]))

theorem Exec.trans {q i p o r z} (h : M.Exec q i p o) (g : M.Exec p o r z) :
    M.Exec q i r z := by
  induction h with
  | done => exact g
  | more a _ ih => exact .more a (ih g)

theorem deterministic {q i p o r z} (h : M.Exec q i p o) (g : M.Exec q i r z)
    (end1 : M.stop p = true) (end2 : M.stop r = true) : p = r ∧ o = z := by
  induction h with
  | done =>
    cases g with
    | done => exact ⟨rfl,rfl⟩
    | more h _ => simp [h] at end1
  | more s _ ih =>
    cases g with
    | done => simp [s] at end2
    | more _ h => exact ih h end1
end Machine

/-- Use any injective stream code, e.g. fixed-width binary blocks.
    A reader rejects invalid blocks. -/
structure Code (A : Type) where
  bits : List A → List Bool
  parse : List Bool → Option (List A)
  ok : ∀ w, parse (bits w) = some w

variable (C : Code A)
/-- A comparison on the two observed streams. The two symbol strings l
and r are read independently. They are not compared to one another.
The prefix match consumes l, and only then is the remaining output read. -/
def Detect (q : Q) (v : Tree) (p : Q) (o : List A) : Prop :=
  ∃ a b c l i r z,
    readPair v = some (a,b,c) ∧ C.parse a = some l ∧ C.parse b = some i ∧
    C.parse c = some r ∧ M.Feed q r p z ∧ i ++ z = l ++ o ∧ M.stop p = true

def Accept (q : Q) (i : List A) (p : Q) (o : List A) : Prop :=
  ∃ v, Observed (C.bits i) v ∧ Detect M C q v p o

theorem simulation {q i p o} (hi : i ≠ []) :
    Accept M C q i p o ↔ M.Exec q i p o ∧ M.stop p = true := by
  rw [M.exec_iff hi]
  constructor
  · rintro ⟨v,h,a,b,c,l,j,r,z,obs,la,jb,rc,f,e,s⟩
    obtain ⟨rfl,rfl⟩ := (relation _ _ _ _).mp ⟨v,h,obs⟩
    rw [C.ok] at jb
    rw [la] at rc
    cases jb
    cases rc
    exact ⟨⟨_,_,f,e⟩,s⟩
  · rintro ⟨⟨w,z,f,e⟩,s⟩
    obtain ⟨v,h,obs⟩ := (relation (C.bits i) (C.bits w) (C.bits i) (C.bits w)).mpr ⟨rfl,rfl⟩
    exact ⟨v,h,_,_,_,_,_,_,_,obs,C.ok w,C.ok i,C.ok w,f,e,s⟩

theorem unique_output {q i p o p' o'} (hi : i ≠ []) (h : Accept M C q i p o)
    (h' : Accept M C q i p' o') : p = p' ∧ o = o' := by
  obtain ⟨a,b⟩ := (simulation M C hi).mp h
  obtain ⟨c,d⟩ := (simulation M C hi).mp h'
  exact M.deterministic a c b d
end Pure
#print axioms Pure.simulation
#print axioms Pure.unique_output
