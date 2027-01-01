import Incoming815ActualDivisorV2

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
attribute [local reducible] ActualOutgoingFilledSeam IncomingNativeFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology


open SourceActualCapNativeCoverTransition SourceFiniteFourier
open SourceActualIncomingMetricDeck001


open SourceActualIncomingUnknotCollar001

theorem incoming815_same_E_same_Z_matched_window (_hn : 0<n) (p : Completion.Surface d.disk)
    {a : axisPlane} {r ρ β : ℝ} (hr : 0<r) (hρ : ρ≤r) (hpρ : 0<ρ)
    (ha : a.val∈(S.atlas.charts p).chart.chart.source)
    (k0 : UnitS3 × capAttachmentTimeOpen x d)
    (at0 : (S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion false k0)
    (active : k0.2.val<β)
    {U : Set (IncomingNativeFilledSeam x d n)} (hU : IsOpen U)
    (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (epost : ∀ q,originalCollarAmbient x d S.completion false (E q).val.val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q))
    (Z : C(axisBox a ρ,IncomingNativeFilledSeam x d n))
    (agree : ∀ (q : axisBox a ρ) (hq : q.2.val≠0),Z q=(E (punct778_fromFull hρ q hq)).val)
    (axis : ∀ q,(Z q).val.2=0 ↔ q.2.val=0)
    (emb : IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (Z q))) :
    Matched813Window a r U E (fun z=>z.val.1.2.val) β (incoming773LiftPoint x d n) incomingCapDivisor := by
  let Q : Set (UnitS3 × capAttachmentTimeOpen x d) := {k | k.2.val<β}
  have oq : IsOpen Q := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  obtain ⟨s,hs,hsr,inside⟩ := original795_both_sides_smaller_signed_box x d n S p a false ha k0 at0 r hr
    (fun q=>(E q).val.val.1) epost Q oq active
  apply original813_common_window hρ hpρ hsr hs U hU E (fun z=>z.val.1.2.val) inside
    (incoming773LiftPoint x d n) incomingCapDivisor (fun q=>incoming773LiftPoint x d n (Z q)) emb
  · intro q hq
    rw [agree q hq]
  · intro q
    exact (incoming815_lift_divisor_iff x d n (Z q)).trans (axis q)
#print axioms incoming815_same_E_same_Z_matched_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
