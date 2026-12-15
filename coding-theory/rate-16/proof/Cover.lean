import Witness

namespace Interval
open Polynomial Finset
variable {F : Type} [Field F]

/-- A witness with a prescribed scalar message. -/
def Row (D : Finset F) (k a : ℕ) (f g : F → F) (z : F) (P : F[X]) : Prop :=
  P.natDegree < k ∧ ∃ T : Finset F, T ⊆ D ∧ a ≤ T.card ∧
    (∀ x ∈ T, P.eval x = f x + z * g x) ∧
    ¬ ∃ A B : F[X], A.natDegree < k ∧ B.natDegree < k ∧
        ∀ x ∈ T, A.eval x = f x ∧ B.eval x = g x

theorem row_exists {D : Finset F} {k a : ℕ} {f g : F → F} {z : F}
    (h : Bad D k a f g z) : ∃ P, Row D k a f g z P := by
  obtain ⟨T,u,v,⟨P,d,e⟩,j⟩ := h
  exact ⟨P,d,T,u,v,e,j⟩

private theorem collision {u v a b z w : F} (e : u + z*v = a + z*b)
    (h : u + w*v = a + w*b) (d : v ≠ b) : z = w := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr d)
  linear_combination e - h

/-- Fix one witness. Every other slope on this graph needs its own site
outside that witness, irrespective of the number of joint sites. -/
theorem graph_capacity (D Z : Finset F) (k a : ℕ) (f g : F → F) (A B : F[X])
    (ha : A.natDegree < k) (hb : B.natDegree < k)
    (rows : ∀ z ∈ Z, Row D k a f g z (A+C z*B)) : Z.card ≤ D.card - a + 1 := by
  classical
  by_cases empty : Z = ∅
  · simp [empty]
  obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨_,T,sub,size,ok,_⟩ := rows w hw
  have select (z : F) (hz : z ∈ Z) :
      ∃ x ∈ D, A.eval x + z*B.eval x = f x + z*g x ∧ B.eval x ≠ g x := by
    obtain ⟨_,S,hS,_,good,bad⟩ := rows z hz
    by_contra! lose
    apply bad
    refine ⟨A,B,ha,hb,?_⟩
    intro x hx
    have fit := good x hx
    rw [eval_add,eval_mul,eval_C] at fit
    have eq := lose x (hS hx) fit
    rw [eq] at fit
    exact ⟨add_right_cancel fit,eq⟩
  choose! pick dom fits diff using select
  have bound : (Z.erase w).card ≤ (D \ T).card := by
    apply card_le_card_of_injOn pick
    · intro z hz
      obtain ⟨neq,zin⟩ := mem_erase.mp hz
      refine mem_sdiff.mpr ⟨dom z zin,?_⟩
      intro h
      have other := ok (pick z) h
      rw [eval_add,eval_mul,eval_C] at other
      exact neq (collision (fits z zin) other (diff z zin))
    · intro z hz y hy e
      have zz := (mem_erase.mp hz).2
      have yy := (mem_erase.mp hy).2
      have eq := fits y yy
      rw [← e] at eq
      exact collision (fits z zz) eq (diff z zz)
  rw [card_sdiff_of_subset sub] at bound
  have := card_erase_add_one hw
  omega

/-- If the union of the three joint sets is large enough, every witness
lies on at least one of the three graphs. -/
theorem cover [DecidableEq F] (D : Finset F) (k r : ℕ) (f g : F → F)
    (S : Fin 3 → Finset F) (A B : Fin 3 → F[X])
    (dom : D.card = 16*k) (rad : r ≤ 16*k)
    (dA : ∀ i, (A i).natDegree < k) (dB : ∀ i, (B i).natDegree < k)
    (sub : ∀ i, S i ⊆ D)
    (fit : ∀ i, ∀ y ∈ S i, (A i).eval y = f y ∧ (B i).eval y = g y)
    (mass : r + 3*(k-1) < (univ.biUnion S).card)
    (z : F) (P : F[X]) (row : Row D k (16*k-r) f g z P) :
    ∃ i, P = A i + C z * B i := by
  by_contra! outside
  obtain ⟨dp,T,tD,size,good,_⟩ := row
  let U := univ.biUnion S
  have uD : U ⊆ D := by
    intro x h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact sub i hi
  have small (i : Fin 3) : (T ∩ S i).card ≤ k-1 := by
    by_contra! many
    apply outside i
    refine unique (S := T ∩ S i) dp (lt_of_le_of_lt (natDegree_add_le _ _)
      (max_lt (dA i) (lt_of_le_of_lt (natDegree_C_mul_le _ _) (dB i)))) (by omega) ?_
    intro y hy
    obtain ⟨ht,hj⟩ := mem_inter.mp hy
    rw [good y ht,eval_add,eval_mul,eval_C,(fit i y hj).1,(fit i y hj).2]
  have included : T ⊆ (D \ U) ∪ univ.biUnion (fun i => T ∩ S i) := by
    intro x hx
    by_cases hu : x ∈ U
    · obtain ⟨i,hi,h⟩ := mem_biUnion.mp hu
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hx,h⟩⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨tD hx,hu⟩)
  have cap : (univ.biUnion (fun i => T ∩ S i)).card ≤ 3*(k-1) := by
    apply card_biUnion_le.trans
    have h := sum_le_sum (s := univ) (fun i _ => small i)
    simpa using h
  have bound := (card_le_card included).trans (card_union_le _ _)
  have ucount := card_sdiff_add_card_eq_card uD
  change r + 3*(k-1) < U.card at mass
  omega

/-- Complete the three-graph upper bound once the joint union is large.
This statement counts all bad slopes, independently of a chosen assignment. -/
theorem upper [DecidableEq F] (D Z : Finset F) (k r : ℕ) (f g : F → F)
    (S : Fin 3 → Finset F) (A B : Fin 3 → F[X])
    (dom : D.card = 16*k) (rad : r ≤ 16*k)
    (dA : ∀ i, (A i).natDegree < k) (dB : ∀ i, (B i).natDegree < k)
    (sub : ∀ i, S i ⊆ D)
    (fit : ∀ i, ∀ y ∈ S i, (A i).eval y = f y ∧ (B i).eval y = g y)
    (mass : r + 3*(k-1) < (univ.biUnion S).card)
    (w : ∀ z ∈ Z, Bad D k (16*k-r) f g z) : Z.card ≤ 3*(r+1) := by
  classical
  let M := fun i : Fin 3 => Z.filter (fun z => Row D k (16*k-r) f g z (A i + C z * B i))
  have small (i : Fin 3) : (M i).card ≤ r+1 := by
    have e := graph_capacity D (M i) k (16*k-r) f g (A i) (B i) (dA i) (dB i)
      (fun _ hz => (mem_filter.mp hz).2)
    omega
  have incl : Z ⊆ univ.biUnion M := by
    intro z hz
    obtain ⟨P,hP⟩ := row_exists (w z hz)
    obtain ⟨i,rfl⟩ := cover D k r f g S A B dom rad dA dB sub fit mass z P hP
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hz,hP⟩⟩
  refine (card_le_card incl).trans (card_biUnion_le.trans ?_)
  have h := sum_le_sum (s := univ) (fun i _ => small i)
  simpa using h

end Interval
#print axioms Interval.graph_capacity
#print axioms Interval.cover
#print axioms Interval.upper
