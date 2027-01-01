import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30SphereMVOriginalPositiveCoordinate
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CompactTracePositivePrism
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitContraction SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar
open CurrentSphereGeometry CurrentSphereCycle CurrentFreeMembrane CurrentLoopCircle


open SourceActualCapInteriorModel SourceCapFilledChartedSpace GC01 CurrentCoefficients
open scoped ContDiff Manifold
open SourceActualCapRadialCurtain SourceCapBranchedTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
def slitUpstairs : Set (CapCyclicComplementCover x d n) :=
  capCyclicCoverProjection x d n ⁻¹' range (sourceCapSlitInclusion x d)
theorem slitUpstairs_open : IsOpen (slitUpstairs x d n) :=
  (sourceCapSlitInclusion_range_open x d).preimage (capCyclicCoverProjection_continuous x d n)
def slitUpInFilled : C(slitUpstairs x d n,CapFilledCarrier x d n) :=
  ⟨fun e => capCoverInclusion x d n e.val,(capCoverInclusion_continuous x d n).comp continuous_subtype_val⟩
theorem slitUpInFilled_openEmbedding : IsOpenEmbedding (slitUpInFilled x d n) :=
  (capCoverInclusion_isOpenEmbedding x d n).comp (slitUpstairs_open x d n).isOpenEmbedding_subtypeVal
def slitOpenPart := range (slitUpInFilled x d n)
theorem slitOpenPart_iff (z : CapFilledCarrier x d n) :
    z ∈ slitOpenPart x d n ↔ (capBranchedProjection x d n z).val ∉ sourceRadialCurtain x d := by
  constructor
  · rintro ⟨e,rfl⟩
    have h := e.property
    change capCyclicCoverProjection x d n e.val ∈ range (sourceCapSlitInclusion x d) at h
    rw [sourceCapSlitInclusion_range] at h
    exact h
  · intro hz
    cases z with
    | inl e =>
      have he : e ∈ slitUpstairs x d n := by
        change capCyclicCoverProjection x d n e ∈ range (sourceCapSlitInclusion x d)
        rw [sourceCapSlitInclusion_range]
        exact hz
      exact ⟨⟨e,he⟩,rfl⟩
    | inr p => exact False.elim (hz (sourceCapDivisor_subset_curtain x d ⟨p,rfl⟩))
#print axioms slitOpenPart_iff
#check sourceCapSlitContraction
#check sourceCapSlitContraction_origin
#check sourceCapSlitInclusion_value
#check IsCoveringMap.liftHomotopy_zero
#check IsCoveringMap.liftHomotopy_lifts
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
