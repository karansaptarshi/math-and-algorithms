import Families

namespace Interval
open Polynomial Finset
variable {F : Type} [Field F]

def Flat (G : Finset (Family F)) : Prop :=
  ∀ i ∈ G, ∀ j ∈ G, ∀ k ∈ G,
    (j.1-i.1)*(k.2-i.2) = (j.2-i.2)*(k.1-i.1)

theorem cancel_site (D Z : Finset F) (f g : F → F) (C : Family F)
    (good : Good C) (z : F) (hz : z ∈ Hits D Z f g C) :
    ∃ x ∈ D, C.1.eval x + z*C.2.eval x = f x + z*g x ∧ C.2.eval x ≠ g x := by
  obtain ⟨_,_,T,sub,_,yes,no⟩ := hits_iff.mp hz
  by_contra! h
  apply no
  refine ⟨C.1,C.2,good.1,good.2,?_⟩
  intro x hx
  have b := yes x hx
  rw [eval_add,eval_mul,eval_C] at b
  have e := h x (sub hx) b
  rw [e] at b
  exact ⟨add_right_cancel b,e⟩

/-- A matching nonjoint site can certify at most one slope on its family.
On the joint union of a collinear collection this holds across families. -/
theorem cancellation (A B : Family F) (f g : F → F) (x z w : F)
    (p : A.1.eval x + z*A.2.eval x = f x + z*g x) (a : A.2.eval x ≠ g x)
    (q : B.1.eval x + w*B.2.eval x = f x + w*g x) (b : B.2.eval x ≠ g x)
    (det : (A.1.eval x-f x)*(B.2.eval x-g x) = (A.2.eval x-g x)*(B.1.eval x-f x)) :
    z = w := by
  apply sub_eq_zero.mp
  have h : (z-w)*((A.2.eval x-g x)*(B.2.eval x-g x)) = 0 := by
    linear_combination (B.2.eval x - g x)*p - (A.2.eval x - g x)*q - det
  exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (sub_ne_zero.mpr a) (sub_ne_zero.mpr b))

theorem charging [DecidableEq F] (D Z : Finset F) (f g : F → F) (G : Finset (Family F))
    (good : ∀ i ∈ G, Good i) (flat : Flat G) :
    let U := G.biUnion (Joint D f g)
    (G.biUnion (Hits D Z f g)).card ≤ U.card + (D.card-U.card) * G.card := by
  classical
  intro U
  let Y := G.biUnion (Hits D Z f g)
  have sub : U ⊆ D := by
    intro x hx
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
    exact joint_sub D f g i h
  have pick : ∀ z ∈ Y, ∃ i ∈ G, ∃ x ∈ D,
      i.1.eval x + z*i.2.eval x = f x + z*g x ∧ i.2.eval x ≠ g x := by
    intro z hz
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hz
    exact ⟨i,hi,cancel_site D Z f g i (good i hi) z h⟩
  choose! i ig x xd fit diff using pick
  let T := Y.filter (fun z => x z ∈ U)
  have first : T.card ≤ U.card := by
    apply card_le_card_of_injOn x
    · exact fun _ hz => (mem_filter.mp hz).2
    intro z hz w hw e
    obtain ⟨zy,zu⟩ := mem_filter.mp hz
    have wy := (mem_filter.mp hw).1
    obtain ⟨k,hk,hu⟩ := mem_biUnion.mp zu
    obtain ⟨_,a,b⟩ := joint_iff.mp hu
    have det := congrArg (fun P : F[X] => P.eval (x z))
      (flat k hk (i z) (ig z zy) (i w) (ig w wy))
    simp only [eval_mul,eval_sub,a,b] at det
    have cw := fit w wy
    have dw := diff w wy
    rw [← e] at cw dw
    exact cancellation (i z) (i w) f g (x z) z w (fit z zy) (diff z zy) cw dw det
  have rest : (Y \ T).card ≤ ((D \ U) ×ˢ G).card := by
    apply card_le_card_of_injOn (fun z => (x z,i z))
    · intro z hz
      obtain ⟨hy,ht⟩ := mem_sdiff.mp hz
      exact mem_product.mpr ⟨mem_sdiff.mpr ⟨xd z hy,fun h => ht (mem_filter.mpr ⟨hy,h⟩)⟩,
        ig z hy⟩
    intro z hz w hw e
    have zy := (mem_sdiff.mp hz).1
    have wy := (mem_sdiff.mp hw).1
    have ex : x z = x w := congrArg Prod.fst e
    have ei : i z = i w := congrArg Prod.snd e
    have cw := fit w wy
    have dw := diff w wy
    rw [← ex] at cw dw
    apply cancellation (i z) (i w) f g (x z) z w (fit z zy) (diff z zy) cw dw
    rw [ei,mul_comm]
  rw [card_product,card_sdiff_of_subset sub] at rest
  have len := card_sdiff_add_card_eq_card (show T ⊆ Y from filter_subset _ _)
  change Y.card ≤ _
  omega

/-- A noncollinear rich triple already suffices for a uniform upper bound. -/
theorem nonflat (D : Finset F) (f g : F → F) (G : Finset (Family F))
    (good : ∀ i ∈ G, Good i) (large : ∀ i ∈ G, 10836 ≤ (Joint D f g i).card)
    (nf : ¬Flat G) : Triangle D 2048 10696 f g := by
  unfold Flat at nf
  push Not at nf
  obtain ⟨i,hi,j,hj,k,hk,h⟩ := nf
  let L : Fin 3 → Family F := fun a => if a = 0 then i else if a = 1 then j else k
  have mem (a : Fin 3) : L a ∈ G := by
    unfold L
    split_ifs <;> assumption
  refine ⟨fun a => (L a).1,fun a => (L a).2,fun a => Joint D f g (L a),
    fun a => (good _ (mem a)).1,fun a => (good _ (mem a)).2,?_,
    fun a => joint_sub D f g (L a),?_,?_⟩
  · simpa [L] using h
  · intro a
    exact le_trans (by decide : 10696 ≤ 10836) (large _ (mem a))
  · exact fun _ _ h => (joint_iff.mp h).2

#print axioms charging
#print axioms nonflat
end Interval
