import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualCompactCutPush
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Manifold CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceTruncatedCollarGluing
open SourceActualCollarIdentification SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open Geometry.GP02 PD06
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

/-- Every point of the original compact annular source, including its exact
intrinsic endpoints, lies in the actual retained Completion truncation.
This controls the real time-zero source, not its displaced attaching circles. -/
theorem actual_CT08_whole_original_core_retained (p : PuncturedSource d.disk) :
    p ∈ sigmaCT08RetainedSourceOpen x d G := by
  change actualAttachedTime d.disk (surfaceMap d.disk (surfaceCore d.disk p)) <
    (1 + capAttachmentWidth x d) + 1
  have coreTime : actualAttachedTime d.disk (surfaceMap d.disk (surfaceCore d.disk p)) = 0 := rfl
  rw [coreTime]
  linarith [capAttachmentWidth_pos x d]

def actual_CT08_whole_original_source_to_Sigma :
    C(PuncturedSource d.disk,OriginalSigma x d G) :=
  (sigmaCT08RetainedSourceToSigma x d G).comp
    ⟨fun p => ⟨p,actual_CT08_whole_original_core_retained x d G p⟩,
      continuous_id.subtype_mk (actual_CT08_whole_original_core_retained x d G)⟩

#print axioms actual_CT08_whole_original_core_retained
#print axioms actual_CT08_whole_original_source_to_Sigma
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
