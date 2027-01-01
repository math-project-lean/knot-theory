import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualAngularMVOverlap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualMVProjectionZero
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GP02 PD06 DG01 DG01.RationalCap
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "Y" => OriginalSigma x d G
local notation "A" => ct01ActualRetained x d G
local notation "B" => (ct01ActualIncoming x d G ∪ ct01ActualOutgoing x d G)
local notation "W" => (A ∩ B)
local notation "T" => capAttachmentTimeOpen x d

def ct08ActualAngularToOverlap (side : Bool) (t : T) : C(Circle,↥W) :=
  (ContinuousMap.subtypeVal (ct08PhysicalOverlapSide x d G side)).comp
    (ct08_actual_angular_overlap_homotopy_equiv x d G side t).toFun

theorem ct08_actual_angular_overlap_to_retained_range_H1_iso (side : Bool) (t : T) :
    IsIso (HomologicalComplex.homologyMap (qPush (TopCat.ofHom
      ((ct08OverlapToRetainedRange x d G).comp (ct08ActualAngularToOverlap x d G side t)))) 1) := by
  let ar : originalSurfacePortion x d G ≃ₜ A := (retainedInDivisor_open x d G).isEmbedding.toHomeomorph
  let arf : C(originalSurfacePortion x d G,A) := ⟨ar,ar.continuous⟩
  let j := actual_CT08_physical_seam_retained_map x d G side t
  have e : (ct08OverlapToRetainedRange x d G).comp (ct08ActualAngularToOverlap x d G side t) = arf.comp j := by
    apply ContinuousMap.ext
    intro θ
    apply Subtype.ext
    exact ct08_actual_overlap_angular_readback_in_Sigma x d G side t θ
  rw [e]
  let P := TopCat.toSSet ⋙ ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj coeff) ⋙
    HomologicalComplex.homologyFunctor _ _ 1
  change IsIso (P.map (TopCat.ofHom j ≫ TopCat.ofHom arf))
  rw [Functor.map_comp]
  haveI : IsIso (P.map (TopCat.ofHom j)) := actual_CT08_physical_seam_retained_H1_iso x d G side t
  haveI : IsIso (P.map (TopCat.ofHom arf)) := absoluteSupportEquiv ar.toHomotopyEquiv 1
  infer_instance

#print axioms ct08_actual_angular_overlap_to_retained_range_H1_iso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
