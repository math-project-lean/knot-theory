import Incoming873ActualLocality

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





open SourceActualIncomingBallNative001 SourceOpenCollarGluing


open SourceActualIncomingMetricDeck001

open SourceActualIncomingGlobalMetric001
open SourceOpenInclusionSmooth001
theorem incoming873_honest_chart_image (hn:0<n) (hS:S.GeometryConditions)
 {a:axisPlane} {δ:ℝ} (L:C(axisBox a δ,IncomingNativeFilledSeam x d n))
 (q:axisBox a δ) (O:Set E4) (op:IsOpen O)
 (hp:(incoming773LiftPoint x d n (L q)).val∈O)
 (inside:O⊆(incomingCapBall:Set E4))
 (sub:(incoming863InverseChart (incoming773LiftPoint x d n (L q))) '' O ⊆
  range (fun z=>incoming773LiftPoint x d n (L z))) :
 let j:=incoming863InverseChart (incoming773LiftPoint x d n (L q))
 IsOpen (j '' O) ∧
 ∃V:Set incomingCapBall,IsOpen V ∧ incoming773LiftPoint x d n (L q)∈V ∧ V⊆j '' O ∧
 ∀a∈V,∀b∈V,
 ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn)
 (range (fun z=>incoming773LiftPoint x d n (L z))) a b=
 ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) (j '' O) a b := by
 intro j
 let center:=incoming773LiftPoint x d n (L q)
 let e:=openInclusionPartialDiffeomorph 𝓘(ℝ,E4) incomingCapBall center
 have im:j '' O = (Subtype.val : incomingCapBall→E4) ⁻¹' O := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    change (j y).val∈O
    have src:y∈e.target := by
     rw [openInclusionPartialDiffeomorph_target];exact inside hy
    have inv:=e.right_inv src
    change (j y).val=y at inv
    rw [inv];exact hy
  · intro hz
    exact ⟨z.val,hz,openInclusionPartialDiffeomorph_inverse 𝓘(ℝ,E4) incomingCapBall center z⟩
 have oi:IsOpen (j '' O) := by rw [im];exact op.preimage continuous_subtype_val
 have ci:center∈j '' O := by rw [im];exact hp
 exact ⟨oi,incoming873_same_L_chart_locality x d n S hn hS L q (j '' O) oi ci sub⟩
#print axioms incoming873_honest_chart_image
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
