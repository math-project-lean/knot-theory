import Original792ActualOpenHomeomorphisms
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
open SourceActualSeifertCap
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

def Original802FullLift (p:Completion.Surface d.disk) (a:axisPlane) (r:ℝ) (U:Set (ActualOutgoingFilledSeam x d n)) (E:punctBox (a:=a) (R:=r) ≃ₜ U) : Prop :=
    ∃ ρ : ℝ,0<ρ ∧ ∃ hρ : ρ≤r,
    ∃ Z : C(axisBox a ρ,ActualOutgoingFilledSeam x d n),
      (∀ (q : axisBox a ρ) (hq : q.2.val≠0),Z q=(E (punct778_fromFull hρ q hq)).val) ∧
      (∀ q,originalCollarAmbient x d S.completion true (Z q).val.1 =
        uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
      (∀ q,(Z q).val.2∈range (capBranchInclusion x d n) ↔ q.2.val=0) ∧
      (∀ q : axisBox a ρ,originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart) ∧
      Injective Z ∧
      (∀ (q : axisBox a ρ) (j : ℕ),(Z ((full779_positive n)^[j] q)).val.2=
        (capFilledPositiveDeck x d n)^[j] (Z q).val.2) ∧
      IsOpen (range Z) ∧ IsOpen (range (fun q=>(Z q).val.2)) ∧
      range (fun q=>(Z q).val.2)=capBranchedProjection x d n ⁻¹'
        (capOrdinaryBall x d '' range (fun q=>(Z q).val.1)) ∧
      (IsOpenEmbedding Z ∧ IsOpenEmbedding (fun q=>(Z q).val.2)) ∧ Full792InversePair x d n Z
theorem original802_fullLift_of_given (hn : 0<n) (p:Completion.Surface d.disk) (a:axisPlane) (ha:a.val∈(S.atlas.charts p).chart.chart.source)
    (hp:(S.atlas.charts p).chart.chart a.val∈range (originalCollarAmbient x d S.completion true))
    (r:ℝ) (hr:0<r) (U:Set (ActualOutgoingFilledSeam x d n)) (hU:IsOpen U)
    (E:punctBox (a:=a) (R:=r) ≃ₜ U)
    (H:∀ q,(E q).val.val.2∉range (capBranchInclusion x d n) ∧
      origPunctPos q∈OffAxisSource n (S.atlas.charts p).chart ∧
      originalCollarAmbient x d S.completion true (E q).val.val.1 =
        uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q))
    (deck:∀ q,(E (origPositive n q)).val.val.2=actualFullCapPositiveDeckHomeomorph x d n hn (E q).val.val.2):
    Original802FullLift x d n S p a r U E := by
  obtain ⟨ρ,hpos,hρ,Z,agree,post,axis,source⟩ :=
    outgoing779_actual_full_seam_extension_source x d n S hn p a ha hp r hr U E
      (fun q=>(H q).1) (fun q=>(H q).2.2)
  have inj := outgoing779_full_extension_injective x d n S p hρ E Z agree post axis source
  have iter := outgoing779_full_extension_iterate x d n hρ E Z agree axis deck
  have em := outgoing792_full_extension_openEmbeddings x d n S hn p hρ hU E Z agree post source inj iter
  exact ⟨ρ,hpos,hρ,Z,agree,post,axis,source,inj,iter,
    outgoing786_full_seam_open_range x d n S hn p Z post source iter,
    outgoing786_fullcap_open_range x d n S hn p Z post source iter,
    outgoing786_fullcap_range_preimage x d n hn Z iter,em,outgoing792_full_image_inverses x d n Z em⟩
#print axioms original802_fullLift_of_given
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
