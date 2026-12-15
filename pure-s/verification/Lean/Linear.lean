import Window
import Frames
namespace Pure
open Tree

def hdr := [true,true,false]
def beforeGuard (l : List Bool) := hdr ++ l ++ hdr ++ hdr
def afterGuard (i r : List Bool) := flat (tailCode i) ++ r
def raw (l i r : List Bool) := beforeGuard l ++ flat guard ++ afterGuard i r

theorem form (i c) : flat (copied i c) = raw (flat c) i (flat c) := by
  simp [copied,packet,flat,raw,beforeGuard,hdr,afterGuard]

theorem tail_inj {a b} (e : tailCode a = tailCode b) : a = b := by
  have eq := congrArg inp e
  rw [tailCode,tailCode,input_ok,input_ok] at eq
  exact List.append_cancel_right eq

theorem channels {l i r l' i' r'} (h : hits guard (raw l i r) = 1)
    (e : raw l i r = raw l' i' r') : l = l' ∧ i = i' ∧ r = r' := by
  unfold raw at h e
  obtain ⟨b,k⟩ := unique_marker h e
  unfold beforeGuard at b
  obtain ⟨d,y⟩ := delimit k
  exact ⟨List.append_cancel_left (List.append_cancel_right (List.append_cancel_right b)),tail_inj d,y⟩

variable {A Q : Type} (M : Machine A Q) (B : Block (Option A)) (q0 : Q)

/-- A predicate on a single unframed binary string. The outer chunks
are arbitrary words, with no parsing of binary trees and no comparison
required between the chunks. A single literal marker is required. -/
def RawCheck (v : List Bool) (p : Q) (o : List A) : Prop :=
  hits guard v = 1 ∧ ∃ l i r, v = raw l i r ∧ CheckStack M B q0 (scan l) i (scan r) p o

theorem raw_exact (i) (p : Q) (o : List A) :
    (∃ v, Window i v ∧ RawCheck M B q0 (flat v) p o) ↔
    ∃ w, CheckStack M B q0 w i w p o := by
  constructor
  · rintro ⟨v,h,g,l,z,r,e,d⟩
    obtain ⟨c,_,rfl⟩ := window_iff.mp h
    rw [form] at e g
    obtain ⟨rfl,rfl,rfl⟩ := channels g e
    exact ⟨_,d⟩
  · rintro ⟨w,s⟩
    obtain ⟨c,r,f,h⟩ := safe_words w
    exact ⟨_,window_iff.mpr ⟨_,r,rfl⟩,copy_guard i r h,flat c,i,flat c,form _ _,
      by rw [project,f];exact s⟩

theorem raw_fifo {i : List A} (hi : i ≠ []) (p o) :
    (∃ v, Window (B.code.bits (i.map some)) v ∧ RawCheck M B q0 (flat v) p o) ↔
      M.Exec q0 i p o ∧ M.stop p = true := by
  rw [raw_exact,stack_iff M B hi]

/-- Without the forced duplication, the same test has some accepting
pair of streams precisely when a final control state is reachable
without any queue constraint. The property no longer depends on input. -/
theorem independent (i : List A) (p : Q) :
    (∃ l r o, CheckStack M B q0 l (B.code.bits (i.map some)) r p o) ↔
      ∃ w z, M.Feed q0 w p z ∧ M.stop p = true := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,f⟩
    obtain ⟨z,t,h,_⟩ := Lifo.pass_iff.mp f
    exact ⟨_,_,t,h⟩
  · rintro ⟨w,z,t,h⟩
    exact ⟨B.code.bits (frame3 [] [] (i ++ z).reverse),B.code.bits (frame3 w [] []),
      [],[],(i ++ z).reverse,i,w,[],[],B.code.ok _,B.code.ok _,B.code.ok _,
      Lifo.pass_iff.mpr ⟨_,t,h,List.reverse_reverse _,rfl⟩⟩

namespace TM
open Local
variable (T : TM A Q) (D : Block (Option (Option (Cell A Q))))

def streamInput (t : Tape A Q) := D.code.bits ((input t).map some)

theorem linear {t} (live : T.stop t.state = false) (o) :
    (∃ v, Window (streamInput D t) v ∧
      RawCheck T.block.fifo D T.block.initial (flat v) State.halt o) ↔
      ∃ y, T.Halts t y ∧ o = input y := by
  unfold streamInput input
  rw [raw_fifo _ _ _ (frame_ne _),T.block.fifo.path_iff]
  constructor
  · rintro ⟨⟨_,h⟩,_⟩
    obtain ⟨w,f,rfl⟩ := T.block.sound h
    obtain ⟨y,g,rfl⟩ := T.decode_run f t rfl live
    exact ⟨_,g,rfl⟩
  · rintro ⟨_,g,rfl⟩
    exact ⟨T.block.fifo.path_iff.mp (T.block.complete (T.encode_run g)),rfl⟩
end TM
end Pure
#print axioms Pure.channels
#print axioms Pure.independent
#print axioms Pure.TM.linear
