import OrbitCount
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Two restricted values for a folded norm-one coset
If y = (v²+v⁻²)/2, Frobenius fixes v+v⁻¹ and negates v−v⁻¹.
The two restrictions are imposed simultaneously in the counting argument.
-/
namespace MCA.Fold
open Polynomial MCA.Orbit
variable {F : Type*} [Field F]

theorem sign_half {p e : ℕ} [Fact (Nat.Prime p)] [CharP F p] (hpe : p = 2*e+1)
    (h2 : (2:F) ≠ 0) (v y : F) (hv : v^(p+1) = 1) (hn : v ≠ 0)
    (hy : y = (v^2+(v^2)⁻¹)/2) (hp : y ≠ 1) (hm : y ≠ -1) :
    (frobenius F p) y = y ∧
    (1-y)^e = -((-(2:F)⁻¹)^e) ∧ (-1-y)^e = (-(2:F)⁻¹)^e := by
  let fr := frobenius F p
  have hf : fr v = v⁻¹ := by
    rw [show fr v = v^p from frobenius_def p v]
    apply mul_right_cancel₀ hn
    rw [← pow_succ,hv,inv_mul_cancel₀ hn]
  have hf' : fr v⁻¹ = v := by rw [map_inv₀,hf,inv_inv]
  have a : 1-y = (-(2:F)⁻¹)*(v-v⁻¹)^2 := by
    rw [hy, ← inv_pow, sub_sq]
    have h : (2:F)*v*v⁻¹ = 2 := by rw [mul_assoc,mul_inv_cancel₀ hn,mul_one]
    rw [h, div_eq_mul_inv]
    have hc := mul_inv_cancel₀ h2
    linear_combination hc.symm
  have b : -1-y = (-(2:F)⁻¹)*(v+v⁻¹)^2 := by
    rw [hy, ← inv_pow, add_sq]
    have h : (2:F)*v*v⁻¹ = 2 := by rw [mul_assoc,mul_inv_cancel₀ hn,mul_one]
    rw [h, div_eq_mul_inv]
    have hc := mul_inv_cancel₀ h2
    linear_combination hc
  have hs : (v-v⁻¹)^(2*e) = -1 := by
    have hvv : v-v⁻¹ ≠ 0 := by
      intro h
      apply hp
      exact (sub_eq_zero.mp (by simpa [h] using a : 1-y = 0)).symm
    apply mul_right_cancel₀ hvv
    rw [← pow_succ, ← hpe, ← frobenius_def p]
    change fr _ = _
    rw [map_sub,hf,hf',neg_one_mul,neg_sub]
  have ht : (v+v⁻¹)^(2*e) = 1 := by
    have hvv : v+v⁻¹ ≠ 0 := by
      intro h
      apply hm
      exact (sub_eq_zero.mp (by simpa [h] using b : -1-y = 0)).symm
    apply mul_right_cancel₀ hvv
    rw [← pow_succ, ← hpe, ← frobenius_def p]
    change fr _ = _
    rw [map_add,hf,hf',one_mul,add_comm]
  refine ⟨?_,?_,?_⟩
  · change fr y = y
    rw [hy,← inv_pow,map_div₀,map_add,map_pow,map_pow,hf,hf',map_ofNat,add_comm]
  · rw [a,mul_pow,← pow_mul,hs,mul_neg_one]
  · rw [b,mul_pow,← pow_mul,ht,mul_one]

theorem fixed_coeff {p : ℕ} [Fact (Nat.Prime p)] [CharP F p] (U : Finset F)
    (h : ∀ x ∈ U, (frobenius F p) x = x) (j : ℕ) :
    (V U).coeff j ^ p = (V U).coeff j := by
  rw [← frobenius_def p,← coeff_map]
  have heq : (V U).map (frobenius F p) = V U := by
    unfold V Lagrange.nodal
    rw [Polynomial.map_prod]
    apply Finset.prod_congr rfl
    intro x hx
    rw [Polynomial.map_sub,map_X,map_C,id_eq,h x hx]
  rw [heq]

theorem product_sign {e : ℕ} (U : Finset F) (a b : F)
    (h : ∀ x ∈ U, (a-x)^e = b) : ((V U).eval a)^e = b^U.card := by
  simp only [V,Lagrange.nodal,eval_prod,eval_sub,eval_X,eval_C,id_eq,← Finset.prod_pow]
  rw [← Finset.prod_const]
  exact Finset.prod_congr rfl h

end MCA.Fold
#print axioms MCA.Fold.sign_half
