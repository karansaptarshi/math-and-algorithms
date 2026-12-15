import Prefix
/-!
Every reachable FIFO prefix has one shortlex display, in chronological
order, including for executions that never halt. Use canonical encodings
of every block. No predicate in the two channels compares them directly.
-/
namespace Pure.Blind
variable {A Q : Type} (M : Machine A Q) (B : Block (Option A))
  {q p q' : Q} {i o o' : List A} {n m : Nat} {l r v : Addr}

def certificate (w o : List A) := B.code.bits (frame3 w o (w++o).reverse)

def Test (q : Q) (i : List A) (l r : Addr) (p : Q) (o : List A) (n : Nat) :=
  ∃ (w rem w' o' rem' z : List A) (loaded : List (Option A)),
    w.length = n ∧
    l = B.code.bits (frame3 w o rem) ∧
    r = B.code.bits (frame3 w' o' rem') ∧
    M.Feed q w p z ∧
    Lifo.Load (Lifo.stackWord (i++z) rem) [] loaded ∧
    Lifo.Pop (Lifo.stackWord (w'++o') rem') loaded []

def Recorded (q : Q) (i : List A) (p : Q) (o : List A) (n : Nat) (l : Addr) :=
  ∃ r, Signal (B.code.bits (i.map some)) l r ∧ Test M B q i l r p o n

theorem record_iff : Recorded M B q i p o n l ↔
    ∃ w z, w.length = n ∧ M.Feed q w p z ∧ i ++ z = w ++ o ∧
      l = certificate B w o := by
  constructor
  · rintro ⟨r,g,w,rem,w',o',rem',z,s,hw,a,b,f,push,pop⟩
    obtain rfl := (signal_iff _ _ _).mp g
    have h := congrArg B.code.parse (a.symm.trans b)
    rw [B.code.ok,B.code.ok] at h
    obtain ⟨rfl,rfl,rfl⟩ := frame3_unique (Option.some.inj h)
    have e := (Lifo.load_iff.mp push).symm.trans (Lifo.pop_iff.mp pop)
    rw [List.append_nil,List.append_nil,Lifo.flip] at e
    obtain ⟨h1,h2⟩ := sw_unique e
    rw [← h2,List.reverse_reverse] at h1
    rw [h1] at h2
    exact ⟨w,z,hw,f,h1,by rw [←h2] at a; exact a⟩
  · rintro ⟨w,z,hw,f,e,rfl⟩
    let d := (w++o).reverse
    refine ⟨_,(signal_iff _ _ _).mpr rfl,w,d,w,o,d,z,
      Lifo.stackWord (w++o) d,hw,rfl,rfl,f,Lifo.load_iff.mpr ?_,Lifo.pop_iff.mpr ?_⟩
    · rw [List.append_nil,Lifo.flip,e]
      simp [d]
    · simp

theorem path_feed (hi : i ≠ []) : M.Path n q i p o ↔
    ∃ w z, w.length = n ∧ M.Feed q w p z ∧ i ++ z = w ++ o := by
  constructor
  · intro h
    induction h with
    | done => exact ⟨[],[],rfl,.nil _,by simp⟩
    | @more n q x y p o h _ ih =>
      obtain ⟨w,z,rfl,g,e⟩ := ih (by simp [M.live])
      refine ⟨x :: w, _,rfl,.cons h g,?_⟩
      simpa only [List.cons_append,List.cons.injEq,true_and,List.append_assoc] using e
  · rintro ⟨w,z,rfl,h,e⟩
    induction h generalizing i with
    | nil => simp at e; subst i; exact .done _ _
    | @cons q x y p z h _ ih =>
      cases i with
      | nil => exact (hi rfl).elim
      | cons x' t =>
        simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨rfl,e⟩ := e
        exact .more h (ih (by simp [M.live]) (by rw [List.append_assoc,e]))

theorem clock_iff (hi : i ≠ []) :
    (∃ l, Recorded M B q i p o n l) ↔ M.Path n q i p o := by
  rw [path_feed _ hi]
  constructor
  · rintro ⟨l,h⟩
    obtain ⟨w,z,e,f,u,_⟩ := (record_iff _ _).mp h
    exact ⟨w,z,e,f,u⟩
  · rintro ⟨w,z,e,f,u⟩
    exact ⟨_,(record_iff _ _).mpr ⟨w,z,e,f,u,rfl⟩⟩

theorem identical {w w' z z' : List A} (hi : i ≠ []) (h : M.Feed q w p z)
    (g : M.Feed q w' q' z') (e : i ++ z = w ++ o) (f : i ++ z' = w' ++ o')
    (hw : w.length = w'.length) : w = w' ∧ p = q' ∧ o = o' := by
  induction h generalizing i q' w' z' with
  | nil =>
    cases g with
    | nil =>
      simp at e f
      exact ⟨rfl,rfl,e.symm.trans f⟩
    | cons => simp at hw
  | @cons q x y p z h _ ih =>
    cases g with
    | nil => simp at hw
    | @cons _ x' y' _ _ _ g =>
      cases i with
      | nil => exact (hi rfl).elim
      | cons a i =>
        simp only [List.cons_append,List.cons.injEq] at e f
        obtain ⟨rfl,e⟩ := e
        obtain ⟨rfl,f⟩ := f
        obtain ⟨rfl,rfl,rfl⟩ := ih (i := i ++ M.emit q a) (by simp [M.live]) g
          (by rw [List.append_assoc,e]) (by rw [List.append_assoc,f]) (by simpa using hw)
        exact ⟨rfl,rfl,rfl⟩

theorem unique_record (hi : i ≠ []) (h : Recorded M B q i p o n l)
    (g : Recorded M B q i q' o' n r) : l = r ∧ p = q' ∧ o = o' := by
  obtain ⟨w,z,e,f,u,rfl⟩ := (record_iff _ _).mp h
  obtain ⟨w',z',e',f',u',rfl⟩ := (record_iff _ _).mp g
  obtain ⟨rfl,rfl,rfl⟩ := identical M hi f f' u u' (e.trans e'.symm)
  exact ⟨rfl,rfl,rfl⟩

theorem path_length (h : M.Path n q i p o) : i.length ≤ o.length := by
  induction h with
  | done => exact Nat.le_refl _
  | @more _ q x y _ _ _ _ ih =>
    have := List.length_pos_iff.mpr (M.live q x)
    rw [List.length_append] at ih
    rw [List.length_cons]
    omega

theorem path_order (h : M.Path n q i p o) (g : M.Path m q i q' o')
    (k : n ≤ m) : o.length ≤ o'.length := by
  induction h generalizing m with
  | done => exact path_length M g
  | more _ _ ih =>
    cases g with
    | done => omega
    | more _ f => exact ih f (by omega)

theorem bits_width (l : List (Option A)) :
    (B.code.bits l).length = l.length * B.width := by
  change (l.flatMap B.put).length = _
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,ih,B.len,List.length_cons,Nat.add_mul]
    omega

theorem record_length (h : Recorded M B q i p o n l) :
    l.length = (2*(n + o.length + 1)) * B.width := by
  obtain ⟨w,z,rfl,f,u,rfl⟩ := (record_iff _ _).mp h
  rw [certificate,bits_width]
  congr 1
  simp only [frame3,List.length_append,List.length_map,List.length_cons,List.length_reverse]
  omega

theorem chronological (hi : i ≠ []) (h : Recorded M B q i p o n l)
    (g : Recorded M B q i q' o' m r) (k : n < m) : l.length < r.length := by
  have f := (clock_iff M B hi).mp ⟨_,h⟩
  have f' := (clock_iff M B hi).mp ⟨_,g⟩
  have e := path_order M f f' (Nat.le_of_lt k)
  rw [record_length M B h,record_length M B g]
  exact Nat.mul_lt_mul_of_pos_right (by omega) B.pos
end Pure.Blind
#print axioms Pure.Blind.clock_iff
#print axioms Pure.Blind.unique_record
#print axioms Pure.Blind.record_length
#print axioms Pure.Blind.chronological
