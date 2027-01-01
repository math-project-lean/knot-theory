import Outgoing833FixedWindowDistances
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
def Outgoing833WindowDistances (hn:0<n)
    (g:∀ _z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (p:Completion.Surface d.disk) (a:axisPlane) (δ:ℝ)
    (W:Set (ActualOutgoingFilledSeam x d n)) (_F:punctBox (a:=a) (R:=δ) ≃ₜ W)
    (L:C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (emb:IsOpenEmbedding (fun q=>(L q).val.2)) : Prop :=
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
      ambientIntrinsic (𝓡∂ 4) g (range B) (B u) (B v))

 theorem outgoing833_same_posted_window_consequence (hS:S.GeometryConditions) (hn:0<n) (k:Circle)
    (g:∀ _z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (σ:Measure (CapFilledCarrier x d n)) (ν:Measure ClosedBall4)
    (W0:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V0:TopologicalSpace.Opens ClosedBall4)
    (phys:ActualOutgoingPhysicalTuple x d n S hn k g σ ν W0 V0)
    (β:ℝ) (D2:GG02Data x d n hn S g β) (p:Completion.Surface d.disk) (a:axisPlane) (r:ℝ)
    (U:Set (ActualOutgoingFilledSeam x d n)) (E:punctBox (a:=a) (R:=r) ≃ₜ U)
    (HP:Outgoing794Posting x d n S p a r U E)
    (H:Outgoing822PostedWindow x d n S hn p a r β U E) :
    ∃ δ : ℝ,0<δ ∧ ∃ hδ : δ≤r,∃ W : Set (ActualOutgoingFilledSeam x d n),IsOpen W ∧ W⊆U ∧
    ∃ F : punctBox (a:=a) (R:=δ) ≃ₜ W,
    (∀ q,(F q).val=(E (signed770_shrink hδ q)).val) ∧
    (∀ q,(F q).val.val.1.2.val<β) ∧
    ∃ L : C(axisBox a δ,ActualOutgoingFilledSeam x d n),
    IsOpenEmbedding L ∧ ∃ emb:IsOpenEmbedding (fun q=>(L q).val.2),
    ∃ agree : ∀ q : punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val,
    (∀ q,originalCollarAmbient x d S.completion true (L q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
    (∀ q:axisBox a δ,originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart) ∧
    (∀ q,(L q).val.2∈range (capBranchInclusion x d n) ↔ q.2.val=0) ∧
    range (fun q=>(F q).val.val.2)=range (fun q=>(L q).val.2) \ range (capBranchInclusion x d n) ∧
    Outgoing822DeckData x d n hn L ∧ Outgoing827WindowReadout x d n hn g W F L agree ∧
    Native832Readout x d n S p a δ ∧ Outgoing833WindowDistances x d n S hn g p a δ W F L emb := by
  obtain ⟨δ,hδ,hd,W,ow,wu,F,ag,act,L,ol,ok,agree,post,source,axis,ran,dd⟩ := H
  have HF:Outgoing794Posting x d n S p a δ W F := by
    intro q
    rw [ag q]
    exact HP (signed770_shrink hd q)
  refine ⟨δ,hδ,hd,W,ow,wu,F,ag,act,L,ol,ok,agree,post,source,axis,ran,dd,?_,?_,?_⟩
  · intro u q
    exact outgoing827_posted_window_completion x d n S hn g k σ ν W0 V0 phys W F L ok agree u q
  · exact native828_interior_inverse_and_representatives x d n S hS p a δ
  · exact outgoing833_fixed_window_distances x d n S hS hn k g σ ν W0 V0 phys β D2 p a δ W ow F HF act L ok agree ran
#print axioms outgoing833_same_posted_window_consequence
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
