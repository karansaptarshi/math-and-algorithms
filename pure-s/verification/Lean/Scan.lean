import NoMarker
namespace Pure
open Tree

variable {a b : Tree} {l r : List Bool}

theorem delimit (h : flat a ++ l = flat b ++ r) : a = b ∧ l = r := by
  induction a generalizing b l r with
  | s => cases b <;> simp_all [flat]
  | app a₁ a₂ f g =>
    cases b with
    | s => simp [flat] at h
    | app b₁ b₂ =>
      simp only [flat,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at h
      obtain ⟨rfl,e⟩ := f h
      obtain ⟨rfl,rfl⟩ := g e
      exact ⟨rfl,rfl⟩

def starts (a : Tree) (w : List Bool) : Bool := (flat a).isPrefixOf w

theorem head_test (a b : Tree) (l) : starts a (flat b ++ l) = decide (b = a) := by
  apply Bool.eq_iff_iff.mpr
  rw [starts,List.isPrefixOf_iff_prefix,decide_eq_true_eq]
  exact ⟨fun ⟨_,g⟩ => (delimit g).1.symm, fun e => ⟨l,by rw [e]⟩⟩

/-- Fixed 19-token lookahead for projection. -/
def scan : List Bool → List Bool
  | [] => []
  | a::l => (if starts x₀ (a::l) then [false] else
      if starts x₁ (a::l) then [true] else []) ++ scan l

theorem scan_tree (a : Tree) (l) : scan (flat a ++ l) = readBits a ++ scan l := by
  induction a generalizing l with
  | s => rfl
  | app a b f g =>
    have aux : scan (flat (a ◁ b) ++ l) =
        (if a ◁ b = x₀ then [false] else if a ◁ b = x₁ then [true] else []) ++
        scan (flat a ++ (flat b ++ l)) := by
      have h := head_test x₀ (a ◁ b) l
      have k := head_test x₁ (a ◁ b) l
      rw [flat,List.cons_append,List.append_assoc] at h k ⊢
      rw [scan,h,k]; simp
    rw [aux,f,g,readBits]
    split
    · rename_i eq; cases eq; rfl
    · split
      · rename_i eq; cases eq; rfl
      · simp

theorem project (a : Tree) : scan (flat a) = readBits a := by
  simpa [scan] using scan_tree a []

/-- Count a fixed word with a one-token stride, including overlapping hits. -/
def hits (x : Tree) : List Bool → Nat
  | [] => 0
  | a::l => (if starts x (a::l) then 1 else 0) + hits x l

def occurs (x : Tree) : Tree → Nat
  | s => if s = x then 1 else 0
  | app a b => (if a ◁ b = x then 1 else 0) + (occurs x a + occurs x b)

theorem hits_tree (x a : Tree) (l) : hits x (flat a ++ l) = occurs x a + hits x l := by
  have h := head_test x a l
  induction a generalizing l with
  | s =>
    rw [flat,List.cons_append] at h ⊢
    rw [hits,h,occurs];simp
  | app a b f g =>
    rw [flat,List.cons_append,List.append_assoc] at h ⊢
    rw [hits,h,f _ (head_test _ _ _),g _ (head_test _ _ _),occurs]
    simp [Nat.add_assoc]

theorem num_hits (x a : Tree) : hits x (flat a) = occurs x a := by
  simpa [hits] using hits_tree x a []

theorem none_hit {x a} (h : ¬ Sub x a) : occurs x a = 0 := by
  have ne : a ≠ x := by rintro rfl; exact h (.here _)
  induction a with
  | s => simp [occurs,ne]
  | app a b f g =>
    have l : ¬ Sub x a := fun s => h (.left _ s)
    have r : ¬ Sub x b := fun s => h (.right _ s)
    have ha : a ≠ x := by rintro rfl; exact l (.here _)
    have hb : b ≠ x := by rintro rfl; exact r (.here _)
    simp [occurs,ne,f l ha,g r hb]

theorem suffix_hits (x l r) : hits x r ≤ hits x (l ++ r) := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons b l ih => rw [List.cons_append,hits];omega

theorem positive_hit (x l) : 1 ≤ hits x (flat x ++ l) := by
  rw [hits_tree]
  cases x <;> rw [occurs,ite_eq_left rfl] <;> omega

theorem unique_marker {x : Tree} {a b c d : List Bool}
    (f : hits x (a ++ flat x ++ b) = 1)
    (e : a ++ flat x ++ b = c ++ flat x ++ d) : a = c ∧ b = d := by
  rw [List.append_assoc] at f
  rw [List.append_assoc,List.append_assoc] at e
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨rfl,(delimit e).2⟩
    | cons v c =>
      simp only [List.nil_append,List.cons_append] at f e
      have h := head_test x x b
      rw [e] at h f
      rw [hits,h] at f; simp at f
      have := suffix_hits x c (flat x ++ d)
      have := positive_hit x d
      omega
  | cons v a ih =>
    cases c with
    | nil =>
      simp only [List.nil_append,List.cons_append] at f e
      have h := head_test x x d
      rw [← e] at h
      rw [hits,h] at f; simp at f
      have := suffix_hits x a (flat x ++ b)
      have := positive_hit x b
      omega
    | cons u c =>
      rw [List.cons_append,hits] at f
      have := suffix_hits x a (flat x ++ b)
      have := positive_hit x b
      obtain ⟨rfl,g⟩ := List.cons.inj e
      obtain ⟨rfl,rfl⟩ := ih (by omega) g
      exact ⟨rfl,rfl⟩
end Pure
#print axioms Pure.project
#print axioms Pure.unique_marker

