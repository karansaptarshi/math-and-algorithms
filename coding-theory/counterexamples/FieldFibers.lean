import SmoothExamples

/-!
# Equal fibers of the power map on roots of unity

For an embedding of fields K into F, if K has s distinct s-th roots of
unity and F has sh distinct (sh)-th roots of unity, the h-th power map
from the latter set to the embedded former set has every fiber of size h.
-/

namespace MCA.Orbit

open Polynomial

theorem field_fibers {K F : Type*} [Field K] [Field F] [DecidableEq K] [DecidableEq F]
    (ι : K →+* F) {s h : ℕ} (hs : 0 < s) (hh : 0 < h) (D : Finset F) (E : Finset K)
    (hd : D = nthRootsFinset (s*h) 1) (he : E = nthRootsFinset s 1)
    (hD : D.card = s*h) (hE : E.card = s) :
    (∀ x ∈ D, x^h ∈ E.image ι) ∧
    (∀ y ∈ E.image ι, (D.filter fun x => x^h = y).card = h) ∧
    (1 : F) ∈ E.image ι := by
  have bound (r : ℕ) (y : F) : (nthRootsFinset r y).card ≤ r := by
    rw [nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots r y)
  have hc : (E.image ι).card = s := by
    rw [Finset.card_image_of_injective _ ι.injective, hE]
  have him : E.image ι = nthRootsFinset s 1 := by
    apply Finset.eq_of_subset_of_card_le _ (by rw [hc]; exact bound s 1)
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    rw [he, mem_nthRootsFinset hs] at ha
    rw [mem_nthRootsFinset hs, ← map_pow, ha, map_one]
  have hmap (x : F) (hx : x ∈ D) : x^h ∈ E.image ι := by
    rw [hd, mem_nthRootsFinset (Nat.mul_pos hs hh)] at hx
    rw [him, mem_nthRootsFinset hs, ← pow_mul, Nat.mul_comm h s, hx]
  refine ⟨hmap, ?_, ?_⟩
  · have hle (y : F) (_hy : y ∈ E.image ι) :
        (D.filter fun x => x^h = y).card ≤ h := by
      apply le_trans _ (bound h y)
      apply Finset.card_le_card
      intro x hx
      exact (mem_nthRootsFinset hh y).mpr (Finset.mem_filter.mp hx).2
    apply (Finset.sum_eq_sum_iff_of_le hle).mp
    have hmaps : Set.MapsTo (fun x : F => x^h) (↑D : Set F) (↑(E.image ι) : Set F) :=
      fun x hx => hmap x hx
    rw [← Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_const, smul_eq_mul, hD, hc]
  · rw [him, mem_nthRootsFinset hs, one_pow]

end MCA.Orbit
