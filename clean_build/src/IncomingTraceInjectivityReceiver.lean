import OriginalPhysicalScalarTrace
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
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
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
def IncomingGlobalSensors :
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion) → Prop :=
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  fun gX=>
  ∀ y z:incomingCapBall,y≠z → ∃ F:ActualTwoCapAttachment x d S.completion→ℝ,
    Continuous F ∧ ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) 1
      (F ∘ (Subtype.val : ActualTwoCapComplement x d S.completion→_)) ∧
    ∃ K:ℝ,0<K ∧ (∀ q v,(abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ)
      (F ∘ (Subtype.val : ActualTwoCapComplement x d S.completion→_)) q v))≤K*Real.sqrt (gX.tensor q v v)) ∧
    F (originalFilledIncomingAttachmentPoint x d S.completion y)≠F (originalFilledIncomingAttachmentPoint x d S.completion z)

def IncomingInjectivePhysicalTrace (A:EMetricSpace (ActualTwoCapComplement x d S.completion)) (O:Set incomingCapBall):Prop:=
  letI:=A
  ∃ T:O→Completion (ActualTwoCapComplement x d S.completion),
    Continuous T ∧ Injective T ∧
    (∀a:incomingComplementOpen,∀h:a.val∈O,T ⟨a.val,h⟩=(incomingComplementInclusion x d S.completion a:Completion _)) ∧
    ∀y:O,Tendsto (fun a:ActualTwoCapComplement x d S.completion=>(a:Completion _))
      (comap Subtype.val (𝓝 (originalFilledIncomingAttachmentPoint x d S.completion y.val))) (𝓝 (T y))

theorem originalIncomingTrace_injective_from_sensors (hS:S.GeometryConditions) (hn:0<n) (k:Circle) :
    letI:=S.completion.ambientCharts
    letI:=S.completion.ambientManifold
    ∀ (gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion))
      (A:EMetricSpace (ActualTwoCapComplement x d S.completion))
      (_hm:∀a b,A.edist a b=ambientIntrinsic (𝓡 4) gX.tensor univ a b)
      (O:Set incomingCapBall), IncomingGlobalSensors x d n S gX →
      LiteralPhysicalCompletionReadback A (Subtype.val : incomingComplementOpen→incomingCapBall) (incomingComplementInclusion x d S.completion)
          Subtype.val (originalFilledIncomingAttachmentPoint x d S.completion) O →
      IncomingInjectivePhysicalTrace x d n S A O := by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  intro gX A hm O sensors tr
  letI:=A
  obtain ⟨T,ct,ag,pt⟩:=tr
  refine ⟨T,ct,?_,ag,pt⟩
  intro y z eq
  by_contra ne
  obtain ⟨F,cF,sF,K,hK,bd,diff⟩:=sensors y.val z.val (fun e=>ne (Subtype.ext e))
  obtain ⟨phi,_,_,read⟩:=originalPhysicalScalarReadsFullTrace x d n S hS hn k gX F cF sF K hK bd A hm
  exact diff ((read _ _ (pt y)).symm.trans ((congrArg phi eq).trans (read _ _ (pt z))))
#print axioms originalIncomingTrace_injective_from_sensors
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
