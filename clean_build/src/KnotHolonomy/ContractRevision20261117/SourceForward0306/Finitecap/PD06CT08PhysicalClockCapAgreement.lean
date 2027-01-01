import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualRetainedClockHomotopy
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT01CircleCollarsAreActualIntersections
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open Geometry.GP02
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

/-- Literal incoming endpoint agreement in the physical original Sigma. -/
theorem actual_CT08_retained_clock_incoming_attachment (θ : Circle) (t : capAttachmentTimeOpen x d) :
    sigmaCT08RetainedMap x d G ((actual_CT08_retained_clock_homotopy x d G false t) (1,θ)) =
      sigmaCT08IncomingMap x d G (((actual_CT01_incoming_source_collar x d G) (θ,t)).val) := by
  have h : (actual_CT08_retained_clock_homotopy x d G false t) (1,θ) =
      incomingOriginalSurfaceSeamPt x d G (θ,t) :=
    Subtype.ext (actual_CT08_retained_clock_ends_at_cap_time x d G false t θ)
  rw [h,actual_CT01_incoming_source_collar_read]
  exact (incoming_exact_seam x d G (θ,t)).symm

/-- Literal outgoing endpoint agreement in the physical original Sigma.
The retained angular coordinate is the original outer representative. -/
theorem actual_CT08_retained_clock_outgoing_attachment (θ : Circle) (t : capAttachmentTimeOpen x d) :
    sigmaCT08RetainedMap x d G ((actual_CT08_retained_clock_homotopy x d G true t) (1,θ)) =
      sigmaCT08OutgoingMap x d G (((actual_CT01_outgoing_source_collar x d G) (θ,t)).val) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.ambientCharts
  letI := G.ambientManifold
  let p := (actual_CT08_retained_clock_homotopy x d G true t) (1,θ)
  let a := (outgoing_parameter_seam_glue x d G θ t).choose
  let b := (outgoing_parameter_seam_glue x d G θ t).choose_spec.choose
  have pair := (outgoing_parameter_seam_glue x d G θ t).choose_spec.choose_spec
  have f : p = b := by
    apply Subtype.ext
    apply G.surfaceEmbedding.isEmbedding.injective
    change surfaceMap d.disk (((actual_CT08_retained_clock_homotopy x d G true t) (1,θ)).val) =
      (originalSurfacePointInPiece x d G b).val
    rw [actual_CT08_retained_clock_ends_at_cap_time,actualOpenSurfaceEnd_ambient,pair.2.1]
    rfl
  have outgoing : (((actual_CT01_outgoing_source_collar x d G) (θ,t)).val) = a := by
    rw [actual_CT01_outgoing_source_collar_read]
    rfl
  rw [outgoing]
  change retainedInDivisor x d G p = pushedOutgoingToFull x d G a
  rw [f]
  exact Subtype.ext pair.2.2.symm

#print axioms actual_CT08_retained_clock_incoming_attachment
#print axioms actual_CT08_retained_clock_outgoing_attachment
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
