import FiveCover
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Interval
open Finset Polynomial
variable {F : Type} [DecidableEq F]

def Count (S : Finset F) (M : F → Finset F) (x : F) := (S.filter (fun i => x ∈ M i)).card

theorem one_way (S D : Finset F) (M : F → Finset F) (sub : ∀ i ∈ S, M i ⊆ D) :
    (∑ x ∈ D, Count S M x) = ∑ i ∈ S, (M i).card := by
  simp only [Count,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have e : D.filter (fun x => x ∈ M i) = M i := by
    ext x
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub i hi h,h⟩⟩
  rw [← card_filter,e]

theorem two_way (S D : Finset F) (N M : F → Finset F) (sub : ∀ i ∈ S, N i ⊆ D) :
    (∑ x ∈ D, Count S N x * Count S M x) =
      ∑ i ∈ S, ∑ j ∈ S, (N i ∩ M j).card := by
  calc
    _ = ∑ x ∈ D, ∑ i ∈ S, ∑ j ∈ S, if x ∈ N i ∩ M j then 1 else 0 := by
        apply sum_congr rfl
        intro x _
        simp only [Count,card_filter,sum_mul,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        by_cases h : x ∈ N i <;> simp [h]
    _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i hi
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        have e : D.filter (fun x => x ∈ N i ∩ M j) = N i ∩ M j := by
          ext x
          exact ⟨fun h => (mem_filter.mp h).2,
            fun h => mem_filter.mpr ⟨sub i hi (mem_inter.mp h).1,h⟩⟩
        rw [← card_filter,e]

/-- Numerical last step of a one-sided incidence count. -/
theorem scalar_count (s a b : ℕ) (rows : 10921*s ≤ a)
    (sq : a^2 ≤ 32768*(b+264*a))
    (cap : b ≤ s*(s*2047+20873520+24*30721)) : s ≤ 15378 := by
  by_contra! big
  have delta : (10921*s)^2 + 32768*264*a ≤ a^2 + 32768*264*(10921*s) := by
    have e := Nat.mul_le_mul (show 32768*264 ≤ a+10921*s by omega) (Nat.le_refl (a-10921*s))
    have t := congrArg (fun u => (a+10921*s)*u) (Nat.sub_add_cancel rows)
    have u := congrArg (fun v => 32768*264*v) (Nat.sub_add_cancel rows)
    nlinarith only [e,t,u]
  have bound : (10921*s)^2 ≤ 32768*(s*(s*2047+20873520+24*30721)+264*(10921*s)) := by
    linarith only [delta, sq, cap]
  have g := Nat.mul_le_mul_right s big
  have pos : 0 < s := by omega
  nlinarith only [bound, g, pos]

theorem density (S D : Finset F) (M N : F → Finset F) (size : D.card = 32768)
    (sub : ∀ i ∈ S, M i ⊆ D) (ret : ∀ i ∈ S, N i ⊆ M i)
    (rows : ∀ i ∈ S, 10921 ≤ (M i).card)
    (loss : ∀ x ∈ D, Count S M x ≤ Count S N x + 264)
    (cap : (∑ i ∈ S, ∑ j ∈ S, (N i ∩ M j).card) ≤
      S.card * (S.card*2047+20873520+24*30721)) : S.card ≤ 15378 := by
  apply scalar_count S.card (∑ x ∈ D, Count S M x)
    (∑ x ∈ D, Count S N x * Count S M x)
  · rw [one_way S D M sub,mul_comm]
    simpa using (sum_le_sum (s := S) rows)
  · have sq := sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℕ)) (Count S M)
    simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,size] at sq
    refine sq.trans (Nat.mul_le_mul_left _ ?_)
    rw [mul_sum, ←sum_add_distrib]
    apply sum_le_sum
    intro x hx
    rw [← add_mul,pow_two]
    exact Nat.mul_le_mul_right _ (loss x hx)
  · rw [two_way S D N M (fun i hi => (ret i hi).trans (sub i hi))]
    exact cap

#print axioms one_way
#print axioms two_way
#print axioms scalar_count
#print axioms density
end Interval
