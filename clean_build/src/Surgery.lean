import SignedNeck

/-! A neck uses precisely one source rotation, one target rotation
and their actual discrepancy. State bounds on the inserted values,
including the discrepancy after insertion, with no inverse target map. -/
noncomputable section
namespace Knot036.Excision
open Piece
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

variable {ι κ ι' κ' : Type*}
  [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]
  [AddCommGroup ι'] [Module ℝ ι'] [AddCommGroup κ'] [Module ℝ κ']
  {I K I' K' : Bool → Type*}
  [∀ s, AddCommGroup (I s)] [∀ s, Module ℝ (I s)]
  [∀ s, AddCommGroup (K s)] [∀ s, Module ℝ (K s)]
  [∀ s, AddCommGroup (I' s)] [∀ s, Module ℝ (I' s)]
  [∀ s, AddCommGroup (K' s)] [∀ s, Module ℝ (K' s)]

structure Surgery (A : Piece ι κ) (B : Piece ι' κ')
    (Cap : ∀ s, Piece (I s) (K s)) (Cyl : ∀ s, Piece (I' s) (K' s)) where
  U : (ι × (∀ s, I s)) →ₗ[ℝ] (ι' × (∀ s, I' s))
  V : (κ × (∀ s, K s)) →ₗ[ℝ] (κ' × (∀ s, K' s))
  E : (ι × (∀ s, I s)) →ₗ[ℝ] (κ' × (∀ s, K' s))
  onto : Function.Surjective U
  read : ∀ a, difference (assemble A Cap) (assemble B Cyl) U V a = E a

namespace Surgery
variable {A : Piece ι κ} {B : Piece ι' κ'}
    {Cap : ∀ s, Piece (I s) (K s)} {Cyl : ∀ s, Piece (I' s) (K' s)}
    (T : Surgery A B Cap Cyl) (f : Restriction A) (g : ∀ s, Restriction (Cap s))

local notation "P" => assemble A Cap
local notation "Q" => assemble B Cyl

def Bounds : Prop :=
  comparable (fun a => (P).J ((P).src a)) (fun a => (Q).J ((Q).src (T.U a))) ∧
  comparable (P).tgt ((Q).tgt.comp T.V) ∧
  DenseRange ((Q).tgt.comp T.V) ∧
  ∃ m : ℝ, 0 ≤ m ∧ ∀ a, ‖(Q).tgt (T.E a)‖ ≤ m * ‖(combine A Cap f g).map ((P).src a)‖

theorem index (ha : A.D.IsFredholm) (hc : ∀ s, (Cap s).D.IsFredholm)
    (h : T.Bounds f g) :
    B.D.IsFredholm ∧ (∀ s, (Cyl s).D.IsFredholm) ∧
      B.D.index + ((Cyl false).D.index + (Cyl true).D.index) =
        A.D.index + ((Cap false).D.index + (Cap true).D.index) := by
  obtain ⟨hs,ht,hd,m,hm,he⟩ := h
  refine neck A B Cap Cyl T.U T.V f g ha hc T.onto ⟨hs,ht,hd,m,hm,?_⟩
  intro a
  rw [T.read]
  exact he a

theorem of_energy
    (hs : ∀ a, ‖(P).J ((P).src a)‖ ^ 2 = ‖(Q).J ((Q).src (T.U a))‖ ^ 2)
    (ht : ∀ a, ‖(P).tgt a‖ ^ 2 = ‖(Q).tgt (T.V a)‖ ^ 2)
    (hd : DenseRange ((Q).tgt.comp T.V))
    (m : ℝ) (he : ∀ a, ‖(Q).tgt (T.E a)‖ ^ 2 ≤ m ^ 2 *
      (‖f.map (A.src a.1)‖ ^ 2 + ∑ s, ‖(g s).map ((Cap s).src (a.2 s))‖ ^ 2)) :
    T.Bounds f g := by
  refine ⟨comparable_of_sq _ _ hs,comparable_of_sq _ _ ht,hd,|m|,abs_nonneg _,?_⟩
  intro a
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,sq_abs,combine_norm_sq]
  exact he a

#print axioms index
#print axioms of_energy
end Surgery
end Knot036.Excision
end
