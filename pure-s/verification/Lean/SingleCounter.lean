import Linear
import GuardAll
import Counter

namespace Pure
open Tree

/-- The event test only inspects the first three raw tokens. -/
def lit (t : Tree) := (flat t).take 3 = hdr

theorem gate {i t} (h : Run (send i) t) : Opened t ↔ lit t := by
  constructor
  · rintro ⟨a,b,rfl⟩
    rfl
  · intro e
    rcases send_shape h with ⟨_,_,rfl⟩|g
    · cases e
    · exact g

theorem edge {i t} :
    Window i t ↔ ∃ u, Run (send i) u ∧ ¬lit u ∧ Step u t ∧ lit t := by
  constructor
  · rintro ⟨u,r,f,e,h⟩
    exact ⟨u,r,fun x => f ((gate r).mpr x),e,(gate (r.snoc e)).mp h⟩
  · rintro ⟨u,r,f,e,h⟩
    exact ⟨u,r,fun x => f ((gate r).mp x),e,(gate (r.snoc e)).mpr h⟩

/-- All first events have one unambiguous marker. No filter selecting
favourable reductions is needed for this decoding lemma. -/
theorem event_shape {i t} (h : Window i t) :
    hits guard (flat t) = 1 ∧ ∃ l, flat t = raw l i l := by
  obtain ⟨u,r,rfl⟩ := window_iff.mp h
  exact ⟨copy_guard i r (all_safe r),_,form _ _⟩

def DecodeRaw (v l i r : List Bool) :=
  hits guard v = 1 ∧ ∃ a b, v = raw a i b ∧ scan a = l ∧ scan b = r

theorem square (i l m r : List Bool) :
    (∃ v, Window i v ∧ DecodeRaw (flat v) l m r) ↔ l = r ∧ m = i := by
  constructor
  · rintro ⟨v,h,_,a,b,d,rfl,rfl⟩
    obtain ⟨f,c,e⟩ := event_shape h
    rw [e] at d f
    obtain ⟨rfl,rfl,rfl⟩ := channels f d
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨u,h,z⟩ := all_words l
    exact ⟨_,window_iff.mpr ⟨_,h,rfl⟩,copy_guard _ h (all_safe h),_,_,form _ _,
      (project _).trans z,(project _).trans z⟩

/-- A later observation has a different language, even when the same
raw delimiter, projection and input are retained. -/
theorem product_after (i l r : List Bool) :
    ∃ v t, Window i v ∧ Run v t ∧ DecodeRaw (flat t) l i r := by
  obtain ⟨a,f,x⟩ := all_words l
  obtain ⟨b,g,y⟩ := all_words r
  let t := s ◁ a ◁ (s ◁ packet i ◁ b)
  have h : Window i (copied i G) := window_iff.mpr ⟨_,.refl _,rfl⟩
  have eq : flat t = raw (flat a) i (flat b) := by
    simp [t,flat,raw,beforeGuard,hdr,afterGuard,packet]
  have marker : hits guard (flat t) = 1 := by
    rw [num_hits]
    have k (c d : Tree) : occurs guard (s ◁ c ◁ d) =
        occurs guard (s ◁ c) + occurs guard d := by
      rw [occurs,ite_eq_right (by intro e;cases e),Nat.zero_add]
    have v := copy_guard i f (all_safe f)
    rw [num_hits,copied,k,k,none_hit (all_safe f)] at v
    rw [k,k,none_hit (all_safe g)]
    exact v
  exact ⟨_,t,h,((f.right s).left _).trans ((g.right _).right _),marker,_,_,eq,
    (project _).trans x,(project _).trans y⟩

variable {Q : Type} (M : Counter Q) (q0 : Q)

def RawCounter (v : List Bool) (p : Q) (o : Nat) :=
  ∃ l mid r, DecodeRaw v l mid r ∧ CheckCounter M q0 l mid r p o

theorem one_counter (n : Nat) (p : Q) (o : Nat) :
    (∃ v, Window (List.replicate n true) v ∧ RawCounter M q0 (flat v) p o) ↔
      M.Exec q0 0 n p 0 o ∧ M.instr p = .halt := by
  rw [← counter_iff]
  constructor
  · rintro ⟨v,h,l,mid,r,d,c⟩
    obtain ⟨rfl,rfl⟩ := (square _ _ _ _).mp ⟨_,h,d⟩
    exact ⟨_,c⟩
  · rintro ⟨w,c⟩
    obtain ⟨v,h,d⟩ := (square (List.replicate n true) w _ w).mpr ⟨rfl,rfl⟩
    exact ⟨v,h,_,_,_,d,c⟩
end Pure
#print axioms Pure.edge
#print axioms Pure.square
#print axioms Pure.product_after
#print axioms Pure.one_counter

