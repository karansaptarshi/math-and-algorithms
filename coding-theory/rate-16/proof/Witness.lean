import Twist

namespace Interval
open Polynomial
variable {F I : Type} [Field F]

/-- A scalar fit on a set that admits no joint fit by two messages. -/
def Bad (D : Finset F) (k a : ℕ) (f g : F → F) (z : F) : Prop :=
  ∃ T : Finset F, T ⊆ D ∧ a ≤ T.card ∧
    (∃ P : F[X], P.natDegree < k ∧ ∀ x ∈ T, P.eval x = f x + z * g x) ∧
    ¬ ∃ A B : F[X], A.natDegree < k ∧ B.natDegree < k ∧
        ∀ x ∈ T, A.eval x = f x ∧ B.eval x = g x

private theorem addC {u v : F[X]} {k : ℕ} (a : u.natDegree < k)
    (b : v.natDegree < k) (z : F) : (u + C z * v).natDegree < k :=
  lt_of_le_of_lt (natDegree_add_le _ _) (max_lt a (lt_of_le_of_lt (natDegree_C_mul_le _ _) b))

variable [Fintype F] [Fintype I]

/-- Turn any family of directed mismatches into distinct bad slopes.
The seed words f,g have a joint fit by A i, B i on S i but not at x i.
The transformed words are the same for every index. -/
theorem witnessesAux (D : Finset F) (k a : ℕ) (f g : F → F)
    (x : I → F) (S : I → Finset F) (A B : I → F[X])
    (dA : ∀ i, (A i).natDegree + 1 < k) (dB : ∀ i, (B i).natDegree + 1 < k)
    (site : ∀ i, x i ∈ D) (sub : ∀ i, S i ⊆ D)
    (enough : ∀ i, k ≤ (S i).card) (size : ∀ i, a ≤ (S i).card + 1)
    (fit : ∀ i, ∀ y ∈ S i, (A i).eval y = f y ∧ (B i).eval y = g y)
    (miss : ∀ i, (A i).eval (x i) ≠ f (x i) ∨ (B i).eval (x i) ≠ g (x i))
    (dir : ∀ i j, x i = x j →
      ((B i).eval (x i) - g (x i)) * ((A j).eval (x j) - f (x j)) =
      ((B j).eval (x j) - g (x j)) * ((A i).eval (x i) - f (x i)) → i = j)
    (big : Fintype.card I * Fintype.card I < Fintype.card F) 
    (condition : (F → F) → (F → F) → Prop)
    (extra : ∀ s t : F, condition (fun y => g y + s*y*(f y + t*g y)) (fun y => f y + t*g y)) :
    ∃ f' g' : F → F, ∃ Z : Finset F, condition f' g' ∧ Z.card = Fintype.card I ∧
      ∀ z ∈ Z, Bad D k a f' g' z := by
  classical
  let b := fun i => (A i).eval (x i) - f (x i)
  let c := fun i => (B i).eval (x i) - g (x i)
  have nz : ∀ i, b i ≠ 0 ∨ c i ≠ 0 :=
    fun i => (miss i).imp sub_ne_zero.mpr sub_ne_zero.mpr
  obtain ⟨t,s,z,hz,good⟩ := separate x b c nz dir big
  let G := fun y => f y + t * g y
  let H := fun y => g y + s * y * G y
  refine ⟨H,G,Finset.univ.image z, extra s t, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hz, Finset.card_univ]
  intro u hu
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  have outside : x i ∉ S i := by
    intro hin
    obtain ⟨h,j⟩ := fit i _ hin
    exact (miss i).elim (fun e => e h) (fun e => e j)
  let Q := A i + C t * B i
  let P := B i + C s * (X * Q)
  have da := dA i
  have db := dB i
  have dq : Q.natDegree + 1 < k := by
    have e := natDegree_add_le (A i) (C t * B i)
    have l := natDegree_C_mul_le t (B i)
    unfold Q
    omega
  have dp : P.natDegree < k := by
    apply addC (by omega : (B i).natDegree < k)
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_X]
    omega
  have agree (y : F) (hy : y ∈ S i) : P.eval y = H y ∧ Q.eval y = G y := by
    obtain ⟨e,j⟩ := fit i y hy
    simp [P,Q,H,G,e,j,mul_assoc]
  refine ⟨insert (x i) (S i), Finset.insert_subset (site i) (sub i), ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem outside]
    exact size i
  · refine ⟨P+C (z i)*Q, addC dp (by omega : Q.natDegree < k) _, ?_⟩
    intro y hy
    rw [eval_add,eval_mul,eval_C]
    rcases Finset.mem_insert.mp hy with rfl | h
    · have e := (good i).2
      simp only [b,c] at e
      simp only [P,Q,eval_add,eval_mul,eval_C,eval_X,H,G]
      linear_combination e
    · rw [(agree y h).1,(agree y h).2]
  · rintro ⟨_,U,_,du,hfit⟩
    have eq : U = Q :=
      unique du (by omega) (enough i) (fun y h =>
        ((hfit y (Finset.mem_insert_of_mem h)).2).trans (agree y h).2.symm)
    have e := (hfit (x i) (Finset.mem_insert_self _ _)).2
    rw [eq] at e
    simp only [Q,G,eval_add,eval_mul,eval_C] at e
    apply (good i).1
    simp only [b,c]
    linear_combination e

theorem witnesses (D : Finset F) (k a : ℕ) (f g : F → F)
    (x : I → F) (S : I → Finset F) (A B : I → F[X])
    (dA : ∀ i, (A i).natDegree + 1 < k) (dB : ∀ i, (B i).natDegree + 1 < k)
    (site : ∀ i, x i ∈ D) (sub : ∀ i, S i ⊆ D)
    (enough : ∀ i, k ≤ (S i).card) (size : ∀ i, a ≤ (S i).card + 1)
    (fit : ∀ i, ∀ y ∈ S i, (A i).eval y = f y ∧ (B i).eval y = g y)
    (miss : ∀ i, (A i).eval (x i) ≠ f (x i) ∨ (B i).eval (x i) ≠ g (x i))
    (dir : ∀ i j, x i = x j →
      ((B i).eval (x i) - g (x i)) * ((A j).eval (x j) - f (x j)) =
      ((B j).eval (x j) - g (x j)) * ((A i).eval (x i) - f (x i)) → i = j)
    (big : Fintype.card I * Fintype.card I < Fintype.card F) :
    ∃ f' g' : F → F, ∃ Z : Finset F, Z.card = Fintype.card I ∧
      ∀ z ∈ Z, Bad D k a f' g' z := by
  obtain ⟨p,q,U,_,h⟩ := witnessesAux D k a f g x S A B dA dB site sub enough size fit miss dir big
    (fun _ _ => True) (by intros; trivial)
  exact ⟨p,q,U,h⟩

end Interval
#print axioms Interval.witnesses
