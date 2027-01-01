import Original786BoxBaseOpenV2
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open GG13 GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
open SourceActualSeifertCap
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option maxHeartbeats 500000
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

theorem outgoing786_full_seam_range_preimage (hn : 0<n) (p : Completion.Surface d.disk)
    {a : axisPlane} {ρ : ℝ} (Z : C(axisBox a ρ,ActualOutgoingFilledSeam x d n))
    (post : ∀ q,originalCollarAmbient x d S.completion true (Z q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
    (iter : ∀ (q : axisBox a ρ) (j : ℕ),(Z ((full779_positive n)^[j] q)).val.2=
      (capFilledPositiveDeck x d n)^[j] (Z q).val.2) :
    range Z = (fun w : ActualOutgoingFilledSeam x d n=>originalCollarAmbient x d S.completion true w.val.1) ⁻¹'
      range (fun q : axisBox a ρ=>uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) := by
  ext w
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q,(post q).symm⟩
  · rintro ⟨q,hq⟩
    have param : (Z q).val.1=w.val.1 := (originalCollar_embedding x d S.completion true).injective ((post q).trans hq)
    have ep : capBranchedProjection x d n w.val.2=capBranchedProjection x d n (Z q).val.2 := by
      apply Subtype.ext
      exact w.property.trans ((congrArg (fun v=>(capAttachmentCapPoint x d v).val) param.symm).trans (Z q).property.symm)
    obtain ⟨j,hj⟩ := (originalFullCapProjection_fiber_iff_orbit x d n hn w.val.2 (Z q).val.2).mp ep
    refine ⟨(full779_positive n)^[j.val] q,?_⟩
    exact outgoing779_original_cap_component_injective x d n ((iter q j.val).trans hj.symm)

theorem outgoing786_full_seam_open_range (hn : 0<n) (p : Completion.Surface d.disk)
    {a : axisPlane} {ρ : ℝ} (Z : C(axisBox a ρ,ActualOutgoingFilledSeam x d n))
    (post : ∀ q,originalCollarAmbient x d S.completion true (Z q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
    (source : ∀ q : axisBox a ρ,originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart)
    (iter : ∀ (q : axisBox a ρ) (j : ℕ),(Z ((full779_positive n)^[j] q)).val.2=
      (capFilledPositiveDeck x d n)^[j] (Z q).val.2) : IsOpen (range Z) := by
  rw [outgoing786_full_seam_range_preimage x d n S hn p Z post iter]
  exact (original786_postedBox_open x d n S hn p source).preimage
    ((originalCollar_embedding x d S.completion true).continuous.comp (continuous_fst.comp continuous_subtype_val))
#print axioms outgoing786_full_seam_open_range
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
