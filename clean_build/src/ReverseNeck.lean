import TailCriterion

/-! A single cut-and-paste argument. The closed piece and the original
retained operator are the only Fredholm inputs. Both auxiliary Fredholm
statements and the signed numerical equation follow. -/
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

variable {I K I' K' : Bool → Type*}
  [∀ s, AddCommGroup (I s)] [∀ s, Module ℝ (I s)]
  [∀ s, AddCommGroup (K s)] [∀ s, Module ℝ (K s)]
  [∀ s, AddCommGroup (I' s)] [∀ s, Module ℝ (I' s)]
  [∀ s, AddCommGroup (K' s)] [∀ s, Module ℝ (K' s)]
  {A : Piece ι κ} {B : Piece ι' κ'} {Cap : ∀ s, Piece (I s) (K s)}
  {Cyl : ∀ s, Piece (I' s) (K' s)}
variable (T : Surgery A B Cap Cyl)
local notation "P" => assemble A Cap
local notation "Q" => assemble B Cyl

theorem Surgery.reverse_neck
    (f : Restriction A) (g : ∀ i, Restriction (Cap i))
    (ha : A.D.IsFredholm) (hb : B.D.IsFredholm)
    (h : T.Bounds f g) (he : ∀ i, T.Escapes i) :
    (∀ i, Function.Bijective (Cyl i).D ∧ (Cyl i).D.index = 0) ∧
    (∀ i, (Cap i).D.IsFredholm) ∧
    B.D.index = A.D.index + ((Cap false).D.index + (Cap true).D.index) := by
  obtain ⟨R,hs,ht⟩ := T.lift f g h
  have hZ := fun i => T.escapes_bijective R hs ht ha i (he i)
  have hF (i : Bool) : (Cyl i).D.IsFredholm :=
    (ContinuousLinearEquiv.ofBijective (Cyl i).D (LinearMap.ker_eq_bot.mpr (hZ i).1.1)
      (LinearMap.range_eq_top.mpr (hZ i).1.2)).isFredholm
  obtain ⟨hQ,hq⟩ := assemble_fredholm B Cyl hb hF
  obtain ⟨hP,hp⟩ := R.symm.result hQ
  obtain ⟨_,hC,hsum⟩ := assemble_factors A Cap hP
  refine ⟨hZ,hC,?_⟩
  rw [(hZ false).2,(hZ true).2,add_zero,add_zero] at hq
  exact hq.symm.trans (hp.symm.trans hsum)

#print axioms Surgery.reverse_neck
end Knot036.Excision
end
