import SingleCounter
/-!
Fixed address sequences. Neither a term nor its program input is supplied
to the address generator. Every path uses false for left and true for right.
-/
namespace Pure.Blind
open Tree
abbrev Addr := List Bool
abbrev Plan := List Addr
inductive At : Tree → Addr → Tree → Prop
  | root (a b c) : At (s ◁ a ◁ b ◁ c) [] (a ◁ c ◁ (b ◁ c))
  | left {x y p} (b) : At x p y → At (x ◁ b) (false :: p) (y ◁ b)
  | right {x y p} (a) : At x p y → At (a ◁ x) (true :: p) (a ◁ y)

inductive Walk : Tree → Plan → Tree → Prop
  | nil (x) : Walk x [] x
  | cons {x p y l z} : At x p y → Walk y l z → Walk x (p :: l) z

variable {a b c : Tree} {x y : Plan} {p : Addr}
theorem At.single (ha : At a p b) : Step a b := by
  induction ha with
  | root => exact .root _ _ _
  | left t _ ih => exact .left t ih
  | right t _ ih => exact .right t ih

theorem At.unique (ha : At a p b) (hc : At a p c) : b = c := by
  induction ha generalizing c with
  | root => cases hc; rfl
  | left t _ ih => cases hc; congr 1; apply ih; assumption
  | right t _ ih => cases hc; congr 1; apply ih; assumption

theorem Walk.unique (ha : Walk a x b) (hc : Walk a x c) : b = c := by
  induction ha generalizing c with
  | nil => cases hc; rfl
  | cons h _ ih =>
    cases hc with
    | cons k r => cases h.unique k; exact ih r

theorem Walk.run (h : Walk a x b) : Run a b := by
  induction h with
  | nil => exact .refl _
  | cons e _ ih => exact (Run.one e.single).trans ih

theorem Walk.trans (h : Walk a x b) (r : Walk b y c) : Walk a (x ++ y) c := by
  induction h with
  | nil => exact r
  | cons e _ ih => exact .cons e (ih r)

def side (k : Bool) (ps : Plan) : Plan := ps.map (fun p => k::p)

theorem Walk.L (t) (h : Walk a x b) : Walk (a ◁ t) (side false x) (b ◁ t) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (.left t e) ih

theorem Walk.R (t) (h : Walk a x b) : Walk (t ◁ a) (side true x) (t ◁ b) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (.right t e) ih

inductive Phase where
  | zero
  | first (i k : Nat)
  | second (i k : Nat)
  | jump (k : Nat)
open Phase

def more : Phase → Phase
  | zero => first 0 0
  | first 0 k => second (k+2) k
  | first (i+1) k => first i k
  | second 0 k => jump k
  | second (i+1) k => second i k
  | jump k => first (k+1) (k+1)

def depth : Phase → Nat
  | zero | first 0 _ | second 0 _ => 0
  | first (_+1) _ | second (_+1) _ => 1
  | jump _ => 2

def shift (σ : Phase) (w : Plan) :=
  side true (match depth σ with
  | 0 => w
  | 1 => side false w
  | _ => side false (side false w))

def wrap (u) := s ◁ (s ◁ (s ◁ u))
def comb (u : Tree) : Nat → Tree
  | 0 => wrap u
  | n+1 => wrap u ◁ comb u n
def dc (u k) := comb u k ◁ comb u (k+1)
def A (u : Tree) : Phase → Tree
  | zero => wrap u
  | first i _ | second i _ => comb u i
  | jump k => dc u (k+2)
def B (u : Tree) : Phase → Tree
  | zero => wrap u
  | first _ k => comb u (k+2)
  | second _ k => dc u (k+2)
  | jump k => dc u (k+2) ◁ (wrap u ◁ dc u (k+2))
def J (u σ) := B u σ ◁ (A u σ ◁ B u σ)
def K (u σ) := A u σ ◁ B u σ ◁ J u σ
def site (u σ) := wrap u ◁ A u σ ◁ B u σ
def extra (u σ v) :=
  match depth σ with
  | 0 => v
  | 1 => v ◁ J u σ
  | _ => v ◁ B u σ ◁ J u σ

theorem next (u σ) : K u σ = extra u σ (site u (more σ)) := by
  cases σ with
  | first i _ | second i _ => cases i <;> rfl
  | _ => rfl

theorem follow (u σ t) (r : Walk (site u (more σ)) x b) :
    Walk (t ◁ K u σ) (shift σ x) (t ◁ extra u σ b) := by
  rw [next]
  unfold extra shift
  cases depth σ with
  | zero => exact r.R _
  | succ n =>
    cases n with
    | zero => exact (r.L _).R _
    | succ => exact ((r.L _).L _).R _

theorem grow (u σ) : Walk (site u σ) [[],[],[]] (u ◁ J u σ ◁ K u σ) :=
  .cons (.root _ _ _) (.cons (.root _ _ _) (.cons (.root _ _ _) (.nil _)))

def openBox (w : Plan) : Plan := [[],[],[]] ++ side false (side false w)

theorem box (σ) (r : Walk a x b) :
    Walk (site a σ) (openBox x) (b ◁ J a σ ◁ K a σ) :=
  (grow _ _).trans ((r.L _).L _)

theorem combForest (k) : Forest (comb Pure.x k) := by
  induction k with
  | zero => exact .unit
  | succ _ ih => exact .pair .unit ih

theorem dcForest (k) : Forest (dc Pure.x k) := .pair (combForest _) (combForest _)

theorem AF (σ) : Forest (A Pure.x σ) := by
  cases σ with
  | zero => exact .unit
  | first _ _ | second _ _ => exact combForest _
  | jump _ => exact dcForest _

theorem BF (σ) : Forest (B Pure.x σ) := by
  cases σ with
  | zero => exact .unit
  | first _ _ => exact combForest _
  | second _ _ => exact dcForest _
  | jump _ => exact .pair (dcForest _) (.pair .unit (dcForest _))

theorem JF (σ) : Forest (J Pure.x σ) := .pair (BF _) (.pair (AF _) (BF _))

theorem extra_bits (σ t) : readBits (extra Pure.x σ t) = readBits t := by
  have add (u v) (h : Forest v) : readBits (u ◁ v) = readBits u := by
    rw [split (.inr h.big),h.empty,List.append_nil]
  unfold extra
  cases depth σ with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => exact add _ _ (JF _)
    | succ => exact (add _ _ (JF _)).trans (add _ _ (BF _))

def ink : Bool → Plan
  | false => [[true]]
  | true => [[true],[]]

theorem paint (z) : ∃ m, Walk Pure.x (ink z) m ∧ readBits m = [z] := by
  cases z with
  | false => exact ⟨x₀,.cons (.right _ (.root _ _ _)) (.nil _),by decide⟩
  | true => exact ⟨x₁,.cons (.right _ (.root _ _ _)) (.cons (.root _ _ _) (.nil _)),by decide⟩

def plan (σ : Phase) : List Bool → Plan
  | [] => []
  | z :: w => openBox (ink z) ++ shift σ (plan (more σ) w)

theorem generate (σ w) :
    ∃ t, Walk (site Pure.x σ) (plan σ w) t ∧ readBits t = w := by
  induction w generalizing σ with
  | nil =>
    have h : Forest (site Pure.x σ) := .pair (.pair .unit (AF _)) (BF _)
    exact ⟨_,.nil _,h.empty⟩
  | cons z w ih =>
    obtain ⟨m,r,e⟩ := paint z
    obtain ⟨v,f,g⟩ := ih (more σ)
    have big : 7 ≤ leaves (m ◁ J Pure.x σ) := by
      rw [leaves]; have := (JF σ).big; omega
    refine ⟨_,(box σ r).trans (follow Pure.x σ _ f),?_⟩
    rw [split (.inl big),split (.inr (JF σ).big),e,(JF σ).empty,extra_bits,g]
    rfl
end Pure.Blind
#print axioms Pure.Blind.generate

namespace Pure.Blind
open Tree Phase

def tag := s ◁ s ◁ s ◁ guard
def ash := s ◁ guard ◁ (s ◁ guard)
def trial i := tag ◁ send i ◁ guard
def token i t := tag ◁ copied i t ◁ guard
def spent i t := ash ◁ copied i t ◁ guard
def showPlan (w : Addr) := side false (side true (side true (plan zero w) ++ [[]]))
def burn : Plan := [[false,false]]
def fullPlan (w : Addr) := showPlan w ++ burn

theorem visit (i w) :
    ∃ t, Run G t ∧ readBits t = w ∧
      Walk (trial i) (showPlan w) (token i t) ∧
      Walk (trial i) (fullPlan w) (spent i t) := by
  obtain ⟨t,h,e⟩ := generate zero w
  have r : Walk (send i) (side true (plan zero w) ++ [[]]) (copied i t) :=
    (h.R (s ◁ s ◁ (s ◁ packet i))).trans (.cons (.root _ _ _) (.nil _))
  have d := (r.R tag).L guard
  exact ⟨t,h.run,e,d,d.trans (.cons (.left _ (.left _ (.root _ _ _))) (.nil _))⟩

def agenda (σ : Phase) : List Addr → Plan
  | [] => []
  | w::ws => openBox (fullPlan w) ++ shift σ (agenda (more σ) ws)

def moment (σ : Phase) (w : Addr) : List Addr → Plan
  | [] => openBox (showPlan w)
  | v::vs => openBox (fullPlan v) ++ shift σ (moment (more σ) w vs)

theorem extra_sub (u σ) {t v} (h : Sub t v) : Sub t (extra u σ v) := by
  unfold extra
  cases depth σ with
  | zero => exact h
  | succ n =>
    cases n with
    | zero => exact .left _ h
    | succ => exact .left _ (.left _ h)

theorem complete (i σ ws) : ∃ t, Walk (site (trial i) σ) (agenda σ ws) t := by
  induction ws generalizing σ with
  | nil => exact ⟨_,.nil _⟩
  | cons w ws ih =>
    obtain ⟨_,_,_,_,h⟩ := visit i w
    obtain ⟨_,f⟩ := ih (more σ)
    exact ⟨_,(box σ h).trans (follow (trial i) σ _ f)⟩

theorem visible (i σ w ws) :
    ∃ t v, Walk (site (trial i) σ) (moment σ w ws) t ∧
      Run G v ∧ readBits v = w ∧ Sub (token i v) t := by
  induction ws generalizing σ with
  | nil =>
    obtain ⟨v,r,e,h,_⟩ := visit i w
    exact ⟨_,v,box σ h,r,e,.left _ (.left _ (.here _))⟩
  | cons a ws ih =>
    obtain ⟨_,_,_,_,h⟩ := visit i a
    obtain ⟨_,v,f,r,e,b⟩ := ih (more σ)
    exact ⟨_,v,(box σ h).trans (follow (trial i) σ _ f),r,e,.right _ (extra_sub _ _ b)⟩

theorem side_append (k) (a b) : side k (a++b) = side k a ++ side k b := by
  simp [side]

theorem shift_append (σ) (a b) : shift σ (a++b) = shift σ a ++ shift σ b := by
  unfold shift
  cases depth σ with
  | zero => simp [side_append]
  | succ n => cases n <;> simp [side_append]

theorem inside (σ w ws rest) :
    ∃ x, agenda σ (ws ++ w::rest) = moment σ w ws ++ x := by
  induction ws generalizing σ with
  | nil =>
    refine ⟨side false (side false burn) ++ shift σ (agenda (more σ) rest),?_⟩
    simp [agenda,moment,openBox,fullPlan,side_append,List.append_assoc]
  | cons v ws ih =>
    obtain ⟨x,h⟩ := ih (more σ)
    exact ⟨shift σ x,by simp [agenda,moment,h,shift_append,List.append_assoc]⟩

theorem nested (σ ws rest) : ∃ x, agenda σ (ws++rest) = agenda σ ws ++ x := by
  induction ws generalizing σ with
  | nil => exact ⟨_,rfl⟩
  | cons v ws ih =>
    obtain ⟨x,h⟩ := ih (more σ)
    exact ⟨shift σ x,by simp [agenda,h,shift_append,List.append_assoc]⟩

theorem moment_decode (i σ w ws t) (r : Walk (site (trial i) σ) (moment σ w ws) t) :
    ∃ v, Sub (token i v) t ∧ DecodeRaw (flat (copied i v)) w i w := by
  obtain ⟨u,v,f,h,e,b⟩ := visible i σ w ws
  cases f.unique r
  exact ⟨v,b,copy_guard i h (all_safe h),_,_,form _ _,(project _).trans e,(project _).trans e⟩

theorem shift_length (σ a) : (shift σ a).length = a.length := by
  unfold shift
  cases depth σ with
  | zero => simp [side]
  | succ n => cases n <;> simp [side]

theorem ink_length (b) : 1 ≤ (ink b).length ∧ (ink b).length ≤ 2 := by cases b <;> decide

theorem plan_length (σ w) :
    4*w.length ≤ (plan σ w).length ∧ (plan σ w).length ≤ 5*w.length := by
  induction w generalizing σ with
  | nil => simp [plan]
  | cons z w ih =>
    specialize ih (more σ)
    have := ink_length z
    simp [plan,openBox,shift_length,side,List.length_append]
    omega

theorem cost (σ ws) :
    5*ws.length+4*(ws.map List.length).sum ≤ (agenda σ ws).length ∧
    (agenda σ ws).length ≤ 5*ws.length+5*(ws.map List.length).sum := by
  induction ws generalizing σ with
  | nil => simp [agenda]
  | cons z ws ih =>
    specialize ih (more σ)
    have := plan_length zero z
    simp [agenda,openBox,fullPlan,showPlan,burn,shift_length,side]
    omega

end Pure.Blind
#print axioms Pure.Blind.Walk.unique
#print axioms Pure.Blind.complete
#print axioms Pure.Blind.visible
#print axioms Pure.Blind.inside
#print axioms Pure.Blind.nested
#print axioms Pure.Blind.moment_decode
#print axioms Pure.Blind.cost
