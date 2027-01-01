import Original792FullImageInverses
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
set_option maxHeartbeats 500000
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

theorem outgoing792_original_signed_open_homeomorphisms
    (hn : 0<n) (hS : S.GeometryConditions) (pos : PositiveNormalConvention S)
    (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈(S.atlas.charts p).chart.chart.source)
    (hp : (S.atlas.charts p).chart.chart a.val∈range (originalCollarAmbient x d S.completion true)) :
    ∃ r : ℝ,0<r ∧ ∃ U : Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
    ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
    (∀ q,(E q).val.val.2∉range (capBranchInclusion x d n) ∧
      origPunctPos q∈OffAxisSource n (S.atlas.charts p).chart ∧
      originalCollarAmbient x d S.completion true (E q).val.val.1 =
        uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q)) ∧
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
      (IsOpenEmbedding Z ∧ IsOpenEmbedding (fun q=>(Z q).val.2)) ∧ Full792InversePair x d n Z := by
  obtain ⟨r,hr,U,hU,E,H,ρ,hpos,hρ,Z,agree,post,axis,source,inj,iter,ops,opc,preimage⟩ :=
    outgoing786_original_signed_open_images x d n S hn hS pos p a ha hp
  have emb := outgoing792_full_extension_openEmbeddings x d n S hn p hρ hU E Z agree post source inj iter
  exact ⟨r,hr,U,hU,E,H,ρ,hpos,hρ,Z,agree,post,axis,source,inj,iter,ops,opc,preimage,emb,
    outgoing792_full_image_inverses x d n Z emb⟩
#print axioms outgoing792_original_signed_open_homeomorphisms
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
