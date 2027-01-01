import Incoming800LiftEmbeddingV2
import Incoming799ActiveEmbeddings
import Incoming799PropertyCostSets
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
theorem incoming799_given_E_cost_sets
    (hn : 0<n) (p : Completion.Surface d.disk)
    (a : axisPlane) (r : ℝ) (U : Set (IncomingNativeFilledSeam x d n)) (hU : IsOpen U)
    (E : punctBox (a:=a) (R:=r) ≃ₜ U) (β : ℝ) :
    let A := {q | (E q).val.val.1.2.val < β}
    let up : A → incomingCapBall := fun q=>incoming773LiftPoint x d n (E q.val).val
    let src : A → E4 := fun q=>origPunctPos q.val
    ∀ ret : A → retainedOriginalComplementOpen x d S.completion β,
    incoming787ForwardProperty x d n S hn p β ret up src →
    ∀ a0 b0 : A,incoming799CostConclusion x d n S hn p up src a0 b0 := by
  intro A up src ret base a0 b0
  have emb := incoming799_active_embeddings x d n a r U hU E β (incoming800LiftPoint_openEmbedding x d n)
  exact incoming799_property_cost_sets x d n S hn p β ret up src emb.1 emb.2 base a0 b0
#print axioms incoming799_given_E_cost_sets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
