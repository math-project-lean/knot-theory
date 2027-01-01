import Outgoing805GivenPropertyCosts
set_option maxHeartbeats 2500000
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
set_option maxHeartbeats 8000000
theorem outgoing811_whole_punctBox_costs (hn : 0<n) (p : Completion.Surface d.disk)
    (a : axisPlane) (r : ℝ) (U : Set (ActualOutgoingFilledSeam x d n)) (hU : IsOpen U)
    (E : punctBox (a:=a) (R:=r) ≃ₜ U) (H : Outgoing794Posting x d n S p a r U E)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (β : ℝ)
    (base : Outgoing794Forward x d n S hn p a r U E H g β)
    (active : ∀ q : punctBox (a:=a) (R:=r),(E q).val.val.1.2.val<β) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    let K := fun q : punctBox (a:=a) (R:=r)=>(E q).val.val.2
    ∀ q0 q1 : punctBox (a:=a) (R:=r),
    (∀ L : ℝ,
      ambientPathLength 𝓘(ℝ,Model 4) (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
        (range (origPunctPos (a:=a) (R:=r))) (origPunctPos q0) (origPunctPos q1) L ↔
      ambientPathLength (𝓡∂ 4) g (range K) (K q0) (K q1) L) ∧
    ambientIntrinsic 𝓘(ℝ,Model 4) (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
        (range (origPunctPos (a:=a) (R:=r))) (origPunctPos q0) (origPunctPos q1) =
      ambientIntrinsic (𝓡∂ 4) g (range K) (K q0) (K q1) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro K q0 q1
  let A := {q : punctBox (a:=a) (R:=r) | (E q).val.val.1.2.val<β}
  have src : range (fun q : A=>origPunctPos q.val)=range (origPunctPos (a:=a) (R:=r)) := by
    ext z
    constructor
    · rintro ⟨q,rfl⟩;exact ⟨q.val,rfl⟩
    · rintro ⟨q,rfl⟩;exact ⟨⟨q,active q⟩,rfl⟩
  have dst : range (fun q : A=>(E q.val).val.val.2)=range K := by
    ext z
    constructor
    · rintro ⟨q,rfl⟩;exact ⟨q.val,rfl⟩
    · rintro ⟨q,rfl⟩;exact ⟨⟨q,active q⟩,rfl⟩
  have costs := outgoing805_given_cost_sets x d n S hn p a r U hU E H g β base
    ⟨q0,active q0⟩ ⟨q1,active q1⟩
  have cc := costs.1
  have dd := costs.2.2
  rw [src,dst] at cc dd
  exact ⟨cc,dd⟩
#print axioms outgoing811_whole_punctBox_costs
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
