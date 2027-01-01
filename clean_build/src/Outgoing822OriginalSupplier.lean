import Outgoing822FullPostingTrace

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
attribute [local reducible] ActualOutgoingFilledSeam ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology


open SourceActualCapNativeCoverTransition SourceFiniteFourier
open SourceActualIncomingMetricDeck001


open SourceActualIncomingUnknotCollar001



theorem outgoing822_given_active_posted_window (hn : 0<n) (p:Completion.Surface d.disk) (a:axisPlane) (ha:a.val∈(S.atlas.charts p).chart.chart.source)
    (k:UnitS3 × capAttachmentTimeOpen x d)
    (hk:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true k) (β:ℝ) (hβ:k.2.val<β)
    (r:ℝ) (hr:0<r) (U:Set (ActualOutgoingFilledSeam x d n)) (hU:IsOpen U)
    (E:punctBox (a:=a) (R:=r) ≃ₜ U)
    (H:∀ q,(E q).val.val.2∉range (capBranchInclusion x d n) ∧
      origPunctPos q∈OffAxisSource n (S.atlas.charts p).chart ∧
      originalCollarAmbient x d S.completion true (E q).val.val.1 =
        uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q))
    (deck:∀ q,(E (origPositive n q)).val.val.2=actualFullCapPositiveDeckHomeomorph x d n hn (E q).val.val.2):
    Outgoing822PostedWindow x d n S hn p a r β U E ∧
    Matched813Window a r U E (fun v=>v.val.1.2.val) β (fun v=>v.val.2) (range (capBranchInclusion x d n)) := by
  obtain ⟨ρ,hρ,hρr,Z,agree,post,axis,source,inj,iter,ops,opc,preimage,emb,invs⟩:=
    original802_fullLift_of_given x d n S hn p a ha ⟨k,hk.symm⟩ r hr U hU E H deck
  obtain ⟨s,hs,hsr,J,_,j⟩:=active795_original_smaller_signed_box x d n S p a true ha k hk r hr (fun q=>(E q).val.val.1) (fun q=>(H q).2.2) β hβ
  have win (q:punctBox (a:=a) (R:=s)):(E (signed770_shrink hsr q)).val.val.1.2.val<β:=by
    rw [←(j q).1]
    exact (J q).property
  have result := outgoing822_same_Z_posted_window x d n S hn p hρr hρ hsr hs hU E win Z emb agree post source axis iter
  exact ⟨result,outgoing822_posted_implies_matched x d n S hn p a r β U E result⟩

#print axioms outgoing822_given_active_posted_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
