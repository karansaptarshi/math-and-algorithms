import OrbitSep
import FieldFibers
import FixedCore
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# A counterexample to the first inequality of (5.3)

Target: P. Chojecki, Conjectures and Barriers for RS-MCA, IACR ePrint
2026/1479, Conjecture 5.1, first inequality only. The construction adapts
the quotient pencil in the public OrbitPencil proof at a different length.
See koala_explicit for the concrete result, with no field hypotheses.
-/
namespace MCA.Orbit
open Polynomial

theorem orbit_lower {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
    (ι : K →+* F) {s u m h L : ℕ}
    (hs : 0 < s) (hh : 0 < h) (hm : 0 < m) (hu : m+2 ≤ u)
    (hd : (nthRootsFinset (s*h) (1:F)).card = s*h)
    (he : (nthRootsFinset s (1:K)).card = s)
    (hL : 0 < L) (hnum : (L-1)*(Fintype.card K^(u-m-2)*s) < (s-1).choose u)
    (hsep : s + L*L*m < Fintype.card F) :
    let D := nthRootsFinset (s*h) (1:F)
    ∃ (f g : F → F) (Z : Finset F), Z.card = L ∧
      ∀ z ∈ Z, Bad (m*h) (s*h - ((u+1)*h-1)) D f g z := by
  classical
  intro D
  let E := nthRootsFinset s (1:K)
  obtain ⟨hD,hE,h1⟩ := field_fibers ι hs hh D E rfl rfl hd he
  obtain ⟨Z,α,W,hZ,hα,hp⟩ := marked_list ι E hs rfl he hL hnum hsep
  obtain ⟨f,g,hb⟩ := fixed_core_lift D (E.image ι) hD hE h1 hh hm hu Z α hα W hp
  have hdc : D.card = s*h := hd
  rw [hdc] at hb
  exact ⟨f,g,Z,hZ,hb⟩

local notation "p" => (2130706433 : ℕ)

theorem koala_prime : Nat.Prime p := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 127] }])

local instance : Fact (Nat.Prime p) := ⟨koala_prime⟩

variable {F : Type*} [Field F] [Fintype F]

theorem koala_domain (hq : Fintype.card F = p^6) :
    (nthRootsFinset 2097152 (1:F)).card = 2097152 := by
  classical
  apply subgroup_size (a := (p^6 - 1)/2097152) (by decide)
  rw [hq]
  decide

variable [CharP F p]

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

-- Numerical rows

theorem koala2 (hq : Fintype.card F = p^6) :
    let D := nthRootsFinset 2097152 (1:F)
    ∃ (f g : F → F) (Z : Finset F), Z.card = 4009245024241067461 ∧
      ∀ z ∈ Z, Bad 1048576 978945 D f g z := by
  let ι : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  have he : (nthRootsFinset 512 (1 : ZMod p)).card = 512 := by
    apply subgroup_size (a := (p-1)/512) (by decide)
    rw [ZMod.card]
  refine orbit_lower ι (s := 512) (u := 272) (m := 256) (h := 4096) (L := 4009245024241067461)
    (by decide) (by decide) (by decide) (by decide) (koala_domain hq) he (by decide) ?_ ?_
  · rw [ZMod.card,Nat.choose_eq_fast_choose]
    decide
  · rw [hq]
    decide

theorem koala4 (hq : Fintype.card F = p^6) :
    let D := nthRootsFinset 2097152 (1:F)
    ∃ (f g : F → F) (Z : Finset F), Z.card = 85944656296020411540 ∧
      ∀ z ∈ Z, Bad 524288 1507329 D f g z := by
  let ι : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  have he : (nthRootsFinset 128 (1 : ZMod p)).card = 128 := by
    apply subgroup_size (a := (p-1)/128) (by decide)
    rw [ZMod.card]
  refine orbit_lower ι (s := 128) (u := 35) (m := 32) (h := 16384) (L := 85944656296020411540)
    (by decide) (by decide) (by decide) (by decide) (koala_domain hq) he (by decide) ?_ ?_
  · rw [ZMod.card,Nat.choose_eq_fast_choose]
    decide
  · rw [hq]
    decide

theorem koala8 (hq : Fintype.card F = p^6) :
    let D := nthRootsFinset 2097152 (1:F)
    ∃ (f g : F → F) (Z : Finset F), Z.card = 25460924804916891029 ∧
      ∀ z ∈ Z, Bad 262144 1785857 D f g z := by
  let ι : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  have he : (nthRootsFinset 128 (1 : ZMod p)).card = 128 := by
    apply subgroup_size (a := (p-1)/128) (by decide)
    rw [ZMod.card]
  refine orbit_lower ι (s := 128) (u := 18) (m := 16) (h := 16384) (L := 25460924804916891029)
    (by decide) (by decide) (by decide) (by decide) (koala_domain hq) he (by decide) ?_ ?_
  · rw [ZMod.card,Nat.choose_eq_fast_choose]
    decide
  · rw [hq]
    decide

theorem koala16 (hq : Fintype.card F = p^6) :
    let D := nthRootsFinset 2097152 (1:F)
    ∃ (f g : F → F) (Z : Finset F), Z.card = 367671001583560755 ∧
      ∀ z ∈ Z, Bad 131072 1937409 D f g z := by
  let ι : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  have he : (nthRootsFinset 512 (1 : ZMod p)).card = 512 := by
    apply subgroup_size (a := (p-1)/512) (by decide)
    rw [ZMod.card]
  refine orbit_lower ι (s := 512) (u := 38) (m := 32) (h := 4096) (L := 367671001583560755)
    (by decide) (by decide) (by decide) (by decide) (koala_domain hq) he (by decide) ?_ ?_
  · rw [ZMod.card,Nat.choose_eq_fast_choose]
    decide
  · rw [hq]
    decide

/-- All slopes lie in a single received pencil. Monotonicity gives
    failure both at the stronger agreement and at the conjectured one. -/
theorem koala_contradiction (hq : Fintype.card F = p^6) :
    let D := nthRootsFinset 2097152 (1:F)
    D.card = 2097152 ∧ Fintype.card F / 2^128 = 274980728111395087 ∧
    ¬ Within 1048576 (D.card - 1116048) D 274980728111395087 ∧
    ∀ r ≥ 978945, ¬ BelowTarget 1048576 r D := by
  intro D
  have hd : D.card = 2097152 := koala_domain hq
  have hB : Fintype.card F / 2^128 = 274980728111395087 := by rw [hq]; decide
  obtain ⟨f,g,Z,hc,hb⟩ := koala2 hq
  have hv (r : ℕ) (hr : 978945 ≤ r) : ¬ Within 1048576 r D 274980728111395087 := by
    intro hw
    have := hw f g Z (fun z hz => (hb z hz).mono hr)
    omega
  refine ⟨hd,hB,hv _ (by omega),?_⟩
  intro r hr
  rw [target_iff,hB]
  exact hv r hr

local notation "GF" => GaloisField p 6
noncomputable local instance : Fintype GF := Fintype.ofFinite _

/-- Concrete disproof for the KoalaBear sextic via mathlib's GaloisField. -/
theorem koala_explicit :
    let D := nthRootsFinset 2097152 (1:GF)
    D.card = 2097152 ∧ Fintype.card GF / 2^128 = 274980728111395087 ∧
    ¬ Within 1048576 (D.card - 1116048) D 274980728111395087 ∧
    ∀ r ≥ 978945, ¬ BelowTarget 1048576 r D := by
  apply koala_contradiction
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card p 6 (by decide)

end MCA.Orbit

#print axioms MCA.Orbit.orbit_lower
#print axioms MCA.Orbit.koala2
#print axioms MCA.Orbit.koala4
#print axioms MCA.Orbit.koala8
#print axioms MCA.Orbit.koala16
#print axioms MCA.Orbit.koala_contradiction
#print axioms MCA.Orbit.koala_explicit
