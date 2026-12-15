import Blind
/-!
Input precedes the common fixed generator. A designated display is a
particular instant of the address sequence. The argument that a flat
single-snapshot detector recognizes exactly these instants is in the paper.
-/
namespace Pure.Blind
open Tree Phase
abbrev Stock := site (trial []) zero

def prefixTree (i : List Bool) (u : Tree) := s ◁ tailCode i ◁ u

def Signal (i : List Bool) (l r : List Bool) : Prop :=
  ∃ (prior : List Addr) (t v : Tree),
    Walk (prefixTree i Stock) (side true (moment zero (readBits v) prior)) t ∧
    Sub (token [] v) t ∧ Run G v ∧ DecodeRaw (flat (copied [] v)) l [] r

theorem signal_at (i w prior) :
    ∃ t v, Walk (prefixTree i Stock) (side true (moment zero w prior)) t ∧
      Sub (token [] v) t ∧ Run G v ∧ readBits v = w ∧
      DecodeRaw (flat (copied [] v)) w [] w := by
  obtain ⟨_,v,h,f,e,b⟩ := visible [] zero w prior
  exact ⟨_,v,h.R _,.right _ b,f,e,copy_guard _ f (all_safe f),_,_,form _ _,
    (project _).trans e,(project _).trans e⟩

theorem signal_iff (i l r) : Signal i l r ↔ l = r := by
  constructor
  · rintro ⟨_,_,_,_,_,h,k⟩
    exact ((square [] l [] r).mp ⟨_,window_iff.mpr ⟨_,h,rfl⟩,k⟩).1
  · intro e
    subst r
    obtain ⟨t,v,h,b,f,j,k⟩ := signal_at i l []
    exact ⟨[],t,v,by rw [j];exact h,b,f,k⟩

variable {Q A : Type}

def PredCounter (M : Counter Q) (q : Q) (n : Nat) (l r : Addr) (p : Q) (o : Nat) :=
  M.scan false q n l = some (p,0) ∧
  M.scan true q 0 r = some (p,o) ∧ M.instr p = .halt

theorem prefix_counter (M : Counter Q) (q : Q) (n o : Nat) (p : Q) :
    (∃ l r, Signal (List.replicate n true) l r ∧ PredCounter M q n l r p o) ↔
    M.Exec q n 0 p 0 o ∧ M.instr p = .halt := by
  constructor
  · rintro ⟨l,r,g,h,k,e⟩
    obtain rfl := (signal_iff _ _ _).mp g
    exact ⟨(M.trace_sound h k).2,e⟩
  · rintro ⟨h,e⟩
    obtain ⟨w,h,k⟩ := M.trace_exists h
    exact ⟨_,_,(signal_iff _ _ _).mpr rfl,h,k,e⟩

def PredStack (M : Machine A Q) (B : Block (Option A)) (q : Q)
    (input l r : Addr) (p : Q) (o : List A) : Prop :=
  ∃ (i w rem w' o' rem' z : List A) (loaded : List (Option A)),
    B.code.parse input = some (i.map some) ∧
    B.code.parse l = some (frame3 w o rem) ∧
    B.code.parse r = some (frame3 w' o' rem') ∧
    M.Feed q w p z ∧ M.stop p = true ∧
    Lifo.Load (Lifo.stackWord (i++z) rem) [] loaded ∧
    Lifo.Pop (Lifo.stackWord (w'++o') rem') loaded []

theorem sw_unique {a b c d : List A}
    (h : Lifo.stackWord a b = Lifo.stackWord c d) : a = c ∧ b = d :=
  ⟨(Lifo.split h).1,Lifo.letters (Lifo.split h).2⟩

theorem prefix_fifo (M : Machine A Q) (B : Block (Option A)) (q : Q)
    (i : List A) (hi : i ≠ []) (p : Q) (o : List A) :
    (∃ l r, Signal (B.code.bits (i.map some)) l r ∧
      PredStack M B q (B.code.bits (i.map some)) l r p o) ↔
    M.Exec q i p o ∧ M.stop p = true := by
  rw [M.exec_iff hi]
  constructor
  · rintro ⟨l,r,g,u,w,rem,w',o',rem',z,s,h,a,b,f,stop,push,pop⟩
    obtain rfl := (signal_iff _ _ _).mp g
    rw [B.code.ok] at h
    obtain rfl := Lifo.letters (Option.some.inj h)
    obtain ⟨rfl,rfl,rfl⟩ := frame3_unique (Option.some.inj (a.symm.trans b))
    have e := (Lifo.load_iff.mp push).symm.trans (Lifo.pop_iff.mp pop)
    rw [List.append_nil,List.append_nil,Lifo.flip] at e
    obtain ⟨h1,h2⟩ := sw_unique e
    rw [← h2,List.reverse_reverse] at h1
    exact ⟨⟨w,z,f,h1⟩,stop⟩
  · rintro ⟨⟨w,z,f,e⟩,stop⟩
    let r := (w++o).reverse
    let a := B.code.bits (frame3 w o r)
    refine ⟨a,a,(signal_iff _ _ _).mpr rfl,i,w,r,w,o,r,z,
      Lifo.stackWord (w++o) r,B.code.ok _,B.code.ok _,B.code.ok _,f,stop,
      Lifo.load_iff.mpr ?_,Lifo.pop_iff.mpr ?_⟩
    · rw [List.append_nil,Lifo.flip,e]
      simp [r]
    · simp

theorem prefix_tm (T : TM A Q) (D : Block (Option (Option (Cell A Q))))
    {t : Tape A Q} (live : T.stop t.state = false) (o) :
    (∃ l r, Signal (TM.streamInput D t) l r ∧
      PredStack T.block.fifo D T.block.initial (TM.streamInput D t) l r Local.State.halt o) ↔
    ∃ y, T.Halts t y ∧ o = TM.input y := by
  unfold TM.streamInput TM.input
  rw [prefix_fifo _ _ _ _ (Local.frame_ne _),T.block.fifo.path_iff]
  constructor
  · rintro ⟨⟨_,h⟩,_⟩
    obtain ⟨y,g,rfl⟩ := T.block.sound h
    obtain ⟨y,j,rfl⟩ := T.decode_run g t rfl live
    exact ⟨_,j,rfl⟩
  · rintro ⟨_,g,rfl⟩
    exact ⟨T.block.fifo.path_iff.mp (T.block.complete (T.encode_run g)),rfl⟩

end Pure.Blind
#print axioms Pure.Blind.signal_at
#print axioms Pure.Blind.prefix_counter
#print axioms Pure.Blind.prefix_fifo
#print axioms Pure.Blind.prefix_tm
