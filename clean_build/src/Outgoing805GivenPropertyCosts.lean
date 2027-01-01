import OutgoingBasedPhysicalFields
import Actual796ActiveEmbeddings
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
theorem outgoing805_given_cost_sets (hn : 0<n) (p : Completion.Surface d.disk)
    (a : axisPlane) (r : ℝ) (U : Set (ActualOutgoingFilledSeam x d n)) (hU : IsOpen U)
    (E : punctBox (a:=a) (R:=r) ≃ₜ U) (H : Outgoing794Posting x d n S p a r U E)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (β : ℝ)
    (base : Outgoing794Forward x d n S hn p a r U E H g β) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    let A := {q | (E q).val.val.1.2.val < β}
    let up : A → CapFilledCarrier x d n := fun q=>(E q.val).val.val.2
    ∀ q0 q1 : A,
    (∀ L : ℝ,
      ambientPathLength 𝓘(ℝ,Model 4) (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
        (range (fun q : A=>origPunctPos q.val)) (origPunctPos q0.val) (origPunctPos q1.val) L ↔
      ambientPathLength (𝓡∂ 4) g (range up) (up q0) (up q1) L) ∧
    {L : ℝ | ambientPathLength 𝓘(ℝ,Model 4) (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
        (range (fun q : A=>origPunctPos q.val)) (origPunctPos q0.val) (origPunctPos q1.val) L} =
      {L : ℝ | ambientPathLength (𝓡∂ 4) g (range up) (up q0) (up q1) L} ∧
    ambientIntrinsic 𝓘(ℝ,Model 4) (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
        (range (fun q : A=>origPunctPos q.val)) (origPunctPos q0.val) (origPunctPos q1.val) =
      ambientIntrinsic (𝓡∂ 4) g (range up) (up q0) (up q1) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro A up q0 q1
  let f : A → Model 4 := fun q=>origPunctPos q.val
  let m := actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
  obtain ⟨hf,hu⟩ := outgoing796_active_embeddings x d n a r U hU E β
  have forward : ∀ η : ℝ → A,(∀ t∈Icc (0:ℝ) 1,ContinuousAt η t) →
      (∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Model 4) 1 (f ∘ η) t) →
      ambientPathLength (𝓡∂ 4) g (range up) (up (η 0)) (up (η 1))
        (∫ t in (0:ℝ)..1,ambientSpeed 𝓘(ℝ,Model 4) m (f ∘ η) t) := by
    intro η ct sc
    have raw := base 0 (fun _=>η) (fun _=>ct)
      (fun _ t ht=>Or.inl ((sc t ht).contDiffAt)) (fun i=>Fin.elim0 i)
    obtain ⟨_,_,_,_,_,_,uppath,_⟩ := raw
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.zero_add,one_nsmul] at uppath
    convert uppath using 1
    apply intervalIntegral.integral_congr
    intro t ht
    unfold ambientSpeed ambientVelocity
    rw [mfderiv_eq_fderiv]
    rfl
  have backward : ∀ η : ℝ → A,(∀ t∈Icc (0:ℝ) 1,ContinuousAt η t) →
      (∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 (up ∘ η) t) →
      ambientPathLength 𝓘(ℝ,Model 4) m (range f) (f (η 0)) (f (η 1))
        (∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g (up ∘ η) t) := by
    intro η ct sc
    have raw := base 0 (fun _=>η) (fun _=>ct)
      (fun _ t ht=>Or.inr (sc t ht)) (fun i=>Fin.elim0 i)
    obtain ⟨_,_,_,_,ul,_,_,natpath⟩ := raw
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.zero_add,one_nsmul] at ul natpath
    rw [←ul] at natpath
    exact natpath
  have iffL (L : ℝ) : ambientPathLength 𝓘(ℝ,Model 4) m (range f) (f q0) (f q1) L ↔
      ambientPathLength (𝓡∂ 4) g (range up) (up q0) (up q1) L :=
    ⟨fun path=>existing796_embedding_transport 𝓘(ℝ,Model 4) (𝓡∂ 4) m g f up hf forward q0 q1 path,
     fun path=>existing796_embedding_transport (𝓡∂ 4) 𝓘(ℝ,Model 4) g m up f hu backward q0 q1 path⟩
  refine ⟨iffL,Set.ext iffL,?_⟩
  apply le_antisymm
  · apply le_iInf
    intro l
    exact iInf_le_of_le ⟨l.val,(iffL l.val).mpr l.property⟩ le_rfl
  · apply le_iInf
    intro l
    exact iInf_le_of_le ⟨l.val,(iffL l.val).mp l.property⟩ le_rfl
#print axioms outgoing805_given_cost_sets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
