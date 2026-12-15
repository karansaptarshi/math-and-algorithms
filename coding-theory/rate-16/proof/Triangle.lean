import Spanning
import Parabola

namespace Interval
open Polynomial Finset
variable {F : Type} [Field F]

/-- A fixed class of pairs, independent of the radius. Each graph has at
least c joint agreements. The determinant is in the polynomial ring. -/
def Triangle (D : Finset F) (k c : ℕ) (f g : F → F) : Prop :=
  ∃ (A B : Fin 3 → F[X]) (S : Fin 3 → Finset F),
    (∀ i, (A i).natDegree < k) ∧ (∀ i, (B i).natDegree < k) ∧
    (A 1-A 0)*(B 2-B 0) ≠ (B 1-B 0)*(A 2-A 0) ∧
    (∀ i, S i ⊆ D) ∧ (∀ i, c ≤ (S i).card) ∧
    (∀ i, ∀ y ∈ S i, (A i).eval y = f y ∧ (B i).eval y = g y)

theorem triangle_cap (D Z : Finset F) (k c r : ℕ) (f g : F → F)
    (hd : D.card = 16*k) (hk : 2 ≤ k) (hr : r ≤ 16*k)
    (massBound : r + 5*(k-1) < 3*c)
    (h : Triangle D k c f g) (w : ∀ z ∈ Z, Bad D k (16*k-r) f g z) :
    Z.card ≤ 3*(r+1) := by
  classical
  obtain ⟨A,B,S,da,db,rank,sub,size,fit⟩ := h
  have e := mass k A B S f g da db fit rank
  have e0 := size 0
  have e1 := size 1
  have e2 := size 2
  exact upper D Z k r f g S A B hd hr da db sub fit (by omega) w

theorem triangle_witness [Fintype F] (D : Finset F) (k c l : ℕ)
    (space : 3*l ≤ D.card) (hk : 2 ≤ k) (hl : k ≤ l) (hc : c ≤ l)
    (labels : 4 ≤ Fintype.card F)
    (big : (3*(D.card-l)) * (3*(D.card-l)) < Fintype.card F) :
    ∃ f g : F → F, ∃ Z : Finset F, Triangle D k c f g ∧ Z.card = 3*(D.card-l) ∧
      ∀ z ∈ Z, Bad D k (l+1) f g z := by
  apply parabolaAux D 3 k l space hk hl labels big (Triangle D k c)
  intro t h S ht sub len eq s b
  let B := fun i => C (t i + b*t i ^ 2)
  let A := fun i => C (t i ^ 2) + C s * (X * B i)
  have db : ∀ i, (B i).natDegree = 0 := fun _ => natDegree_C _
  refine ⟨A,B,S,?_,?_,?_,sub,?_,?_⟩
  · intro i
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    apply max_lt
    · rw [natDegree_C];omega
    apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_X,db]
    omega
  · intro i
    rw [db]
    omega
  · intro hdet
    have u := congrArg (fun P : F[X] => P.eval 0) hdet
    simp [A,B] at u
    have d : (t 1-t 0)*(t 2-t 0)*(t 1-t 2) = 0 := by
      linear_combination u
    exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (ht.ne (by decide)))
      (sub_ne_zero.mpr (ht.ne (by decide)))) (sub_ne_zero.mpr (ht.ne (by decide)))) d
  · intro i
    rw [len]
    exact hc
  · intro i y hy
    simp [A,B,(eq i y).mp hy,mul_assoc]

/-- The max is attained at each radius, possibly by different words.
No assumptions on extraction, the characteristic or the site locations. -/
theorem triangle_interval [Fintype F] (D : Finset F) (hd : D.card = 32768)
    (hq : 65559*65559 < Fintype.card F) (r : ℕ) (lo : 21845 ≤ r) (hi : r ≤ 21852) :
    (∀ (f g : F → F) (Z : Finset F), Triangle D 2048 10696 f g →
      (∀ z ∈ Z, Bad D 2048 (32768-r) f g z) → Z.card ≤ 3*(r+1)) ∧
    ∃ f g : F → F, ∃ Z : Finset F, Triangle D 2048 10696 f g ∧
      Z.card = 3*(r+1) ∧ ∀ z ∈ Z, Bad D 2048 (32768-r) f g z := by
  constructor
  · intro f g Z h w
    exact triangle_cap D Z 2048 10696 r f g hd (by decide) (by omega) (by omega) h w
  · have e : 3*(D.card-(32767-r)) = 3*(r+1) := by omega
    have b : 3*(D.card-(32767-r)) ≤ 65559 := by omega
    have q := lt_of_le_of_lt (Nat.mul_le_mul b b) hq
    have m := triangle_witness D 2048 10696 (32767-r)
      (by omega) (by omega) (by omega) (by omega) (by omega) q
    rw [e, show 32767-r+1 = 32768-r by omega] at m
    exact m

#print axioms triangle_cap
#print axioms triangle_witness
#print axioms triangle_interval
end Interval
