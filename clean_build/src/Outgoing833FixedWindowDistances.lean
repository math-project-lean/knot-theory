import Native832Readout
import Outgoing827OriginalPostedConsumer
set_option allowUnsafeReducibility true in
attribute [local reducible] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.ActualOutgoingFilledSeam KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.punctBox KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingNativeSeamTopology
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledCompact SourceCapFilledHausdorff
theorem outgoing833_fixed_window_distances (hS:S.GeometryConditions) (hn:0<n) (k:Circle)
    (g:∀ _z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (σ:Measure (CapFilledCarrier x d n)) (ν:Measure ClosedBall4)
    (W0:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V0:TopologicalSpace.Opens ClosedBall4)
    (phys:ActualOutgoingPhysicalTuple x d n S hn k g σ ν W0 V0)
    (β:ℝ) (D2:GG02Data x d n hn S g β) (p:Completion.Surface d.disk) (a:axisPlane) (δ:ℝ)
    (W:Set (ActualOutgoingFilledSeam x d n)) (ow:IsOpen W)
    (F:punctBox (a:=a) (R:=δ) ≃ₜ W) (HF:Outgoing794Posting x d n S p a δ W F)
    (active:∀q,(F q).val.val.1.2.val<β)
    (L:C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (emb:IsOpenEmbedding (fun q=>(L q).val.2))
    (agree:∀q:punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val)
    (ran:range (fun q=>(F q).val.val.2)=range (fun q=>(L q).val.2) \ range (capBranchInclusion x d n)) :
    letI:=S.completion.ambientCharts
    letI:=S.completion.ambientManifold
    letI:=capFilledChartedSpace x d n hn
    letI:=capFilledIsManifold x d n hn
    let B:C(axisBox a δ,CapFilledCarrier x d n):=⟨fun q=>(L q).val.2,emb.continuous⟩
    (∀u v:punctBox (a:=a) (R:=δ),
      ambientIntrinsic 𝓘(ℝ,Model 4) (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
        (range (originalBoxPos (a:=a) (R:=δ))) (origPunctPos u) (origPunctPos v)=
      ambientIntrinsic (𝓡∂ 4) g (range B) (B (incDiskBox u)) (B (incDiskBox v))) ∧
    (∀u v:axisBox a δ,
      ambientIntrinsic 𝓘(ℝ,Model 4) (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
        (range (originalBoxPos (a:=a) (R:=δ))) (originalBoxPos u) (originalBoxPos v)=
      ambientIntrinsic (𝓡∂ 4) g (range B) (B u) (B v)) := by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  letI : CompactSpace (CapFilledCarrier x d n):=capFilled_compactSpace x d n hn
  letI : T2Space (CapFilledCarrier x d n):=capFilled_t2Space x d n
  intro B
  have reg (q:punctBox (a:=a) (R:=δ)) : B (incDiskBox q)=(F q).val.val.2 :=
    congrArg (fun z:ActualOutgoingFilledSeam x d n=>z.val.2) (agree q)
  have eq (u v:punctBox (a:=a) (R:=δ)) :
      ambientIntrinsic 𝓘(ℝ,Model 4) (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
        (range (originalBoxPos (a:=a) (R:=δ))) (origPunctPos u) (origPunctPos v)=
      ambientIntrinsic (𝓡∂ 4) g (range B) (B (incDiskBox u)) (B (incDiskBox v)) := by
    have cost := (outgoing811_whole_punctBox_costs x d n S hn p a δ W ow F HF g β
      (D2.signedLengths.2 p a δ W F HF).1 active u v).2
    have target := (outgoing811_physical_full_piece x d n S hn k g σ ν W0 V0 phys
      ⟨range B,emb.isOpen_range⟩ (range (fun q=>(F q).val.val.2)) ran _ _ (HF u).1 (HF v).1).1
    rw [reg u,reg v]
    exact (D2.removeNormalAxis p a δ u v).1.symm.trans (cost.trans target)
  exact ⟨eq,original820_all_full_piece_endpoints x d n S (𝓡∂ 4) hS p a δ B emb g
    phys.2.1 phys.2.2.1.continuous eq⟩
#print axioms outgoing833_fixed_window_distances
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
