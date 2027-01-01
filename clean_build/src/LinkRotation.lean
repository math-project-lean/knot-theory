import OperatorLinks
import Surgery

/-! The compact comparison with both core identities, before imposing
any Fredholm assumptions on the auxiliary pieces. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1540000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
open ContinuousLinearMap Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace Knot036.Excision
open Piece

variable {ι κ ι' κ' : Type*}
  [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]
  [AddCommGroup ι'] [Module ℝ ι'] [AddCommGroup κ'] [Module ℝ κ']

private theorem joint {I X Y : Type*}
    [AddCommGroup I] [Module ℝ I] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (a : I →ₗ[ℝ] X) (b : I →ₗ[ℝ] Y)
    (i j : I) (r : ℝ) :
    ∃ k, a k = a i + r • a j ∧ b k = b i + r • b j :=
  ⟨i+r • j,by rw [map_add,map_smul],by rw [map_add,map_smul]⟩

theorem Piece.link_of_estimates (A : Piece ι κ) (B : Piece ι' κ')
    (R : ι →ₗ[ℝ] ι') (F : κ →ₗ[ℝ] κ') (L : Restriction A)
    (hs : Function.Surjective R) (h : Estimates A B R F L) :
    ∃ U : IsoLink A.D B.D, (∀ i, U.src (A.src i) = B.src (R i)) ∧
      (∀ j, U.tgt (A.tgt j) = B.tgt (F j)) := by
  obtain ⟨⟨c,hc,hsrc⟩,⟨b,_,htgt⟩,hfull,m,hm,hlocal⟩ := h
  have hd : DenseRange (B.src.comp R) := by
    intro x
    refine closure_mono ?_ (B.source_dense x)
    rintro _ ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := hs y
    exact ⟨z,rfl⟩
  obtain ⟨V,hV⟩ := core_bilateral A.tgt (B.tgt.comp F) A.target_dense hfull
    (joint _ _) b b (fun j => (htgt j).1) (fun j => (htgt j).2)
  have hg (i : ι) : ‖B.D (B.src (R i)) - V (A.D (A.src i))‖ ≤ m * ‖L.map (A.src i)‖ := by
    rw [A.read,hV,B.read,LinearMap.comp_apply,← map_sub]
    exact hlocal i
  obtain ⟨U,hU⟩ := graph_equivalence A.J A.D B.J B.D V A.src (B.src.comp R)
    A.source_dense hd (joint _ _) (fun i => A.control _) (fun i => B.control _)
    hc hc hm (fun i => (hsrc i).1) (fun i => (hsrc i).2)
    (fun i => (hg i).trans (mul_le_mul_of_nonneg_left (L.contract _) hm))
  have hK : IsCompactOperator
      (B.D.comp U.toContinuousLinearMap - V.toContinuousLinearMap.comp A.D) := by
    apply compact_on_core _ L.map L.compact A.src A.source_dense m
    intro i
    change ‖B.D (U (A.src i)) - V (A.D (A.src i))‖ ≤ _
    rw [hU]
    exact hg i
  exact ⟨⟨U,V,hK⟩,hU,hV⟩

variable {I K I' K' : Bool → Type*}
  [∀ s, AddCommGroup (I s)] [∀ s, Module ℝ (I s)]
  [∀ s, AddCommGroup (K s)] [∀ s, Module ℝ (K s)]
  [∀ s, AddCommGroup (I' s)] [∀ s, Module ℝ (I' s)]
  [∀ s, AddCommGroup (K' s)] [∀ s, Module ℝ (K' s)]
  {A : Piece ι κ} {B : Piece ι' κ'} {Cap : ∀ s, Piece (I s) (K s)}
  {Cyl : ∀ s, Piece (I' s) (K' s)}
local notation "P" => assemble A Cap
local notation "Q" => assemble B Cyl

theorem Surgery.lift (T : Surgery A B Cap Cyl)
    (f : Restriction A) (g : ∀ i, Restriction (Cap i)) (h : T.Bounds f g) :
    ∃ U : IsoLink (P).D (Q).D, (∀ i, U.src ((P).src i) = (Q).src (T.U i)) ∧
      (∀ j, U.tgt ((P).tgt j) = (Q).tgt (T.V j)) := by
  obtain ⟨hs,ht,hfull,m,hm,he⟩ := h
  apply Piece.link_of_estimates (P) (Q) T.U T.V (combine A Cap f g) T.onto
  refine ⟨hs,ht,hfull,m,hm,?_⟩
  intro i
  rw [T.read]
  exact he i

#print axioms Piece.link_of_estimates
#print axioms Surgery.lift
end Knot036.Excision
end
