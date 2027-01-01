import Incoming799PropertyCostIff
set_option allowUnsafeReducibility true in
attribute [local reducible] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.IncomingNativeFilledSeam KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.punctBox KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.axisPlane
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
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricRestriction001 SourceActualIncomingNativeCapGauge001
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
theorem incoming799_cost_iInf_eq (P Q : ℝ → Prop) (h : ∀ L,P L ↔ Q L) :
    (⨅ l : {L : ℝ // P L},ENNReal.ofReal l.val)=(⨅ l : {L : ℝ // Q L},ENNReal.ofReal l.val) := by
  have eq : P=Q := funext (fun L=>propext (h L))
  subst Q
  rfl

def incoming799CostConclusion (hn : 0<n) (p : Completion.Surface d.disk)
    {A : Type*} (up : A → incomingCapBall) (src : A → E4) (a b : A) : Prop :=
    let G0 := actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
    {L : ℝ | ambientPathLength 𝓘(ℝ,E4) G0 (range src) (src a) (src b) L} =
      {L : ℝ | ambientPathLength (𝓡 4) (incomingGlobalTensor x d S hn) (range up) (up a) (up b) L} ∧
    ambientIntrinsic 𝓘(ℝ,E4) G0 (range src) (src a) (src b) =
      ambientIntrinsic (𝓡 4) (incomingGlobalTensor x d S hn) (range up) (up a) (up b)

theorem incoming799_property_cost_sets (hn : 0<n) (p : Completion.Surface d.disk) (β : ℝ)
    {A : Type*} [TopologicalSpace A] (ret : A → retainedOriginalComplementOpen x d S.completion β)
    (up : A → incomingCapBall) (src : A → E4)
    (hs : IsOpenEmbedding src) (hu : IsOpenEmbedding up)
    (base : incoming787ForwardProperty x d n S hn p β ret up src) (a b : A) :
    incoming799CostConclusion x d n S hn p up src a b := by
  dsimp only [incoming799CostConclusion]
  have h := incoming799_property_cost_iff x d n S hn p β ret up src hs hu base a b
  refine ⟨Set.ext h,?_⟩
  unfold ambientIntrinsic
  exact incoming799_cost_iInf_eq _ _ h
#print axioms incoming799_property_cost_sets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
