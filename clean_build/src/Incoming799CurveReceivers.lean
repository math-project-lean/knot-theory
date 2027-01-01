import Incoming787SameEWitnessPaths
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
theorem incoming799_curve_receivers (hn : 0<n) (p : Completion.Surface d.disk) (β : ℝ)
    {A : Type*} [TopologicalSpace A] (ret : A → retainedOriginalComplementOpen x d S.completion β)
    (up : A → incomingCapBall) (src : A → E4)
    (base : incoming787ForwardProperty x d n S hn p β ret up src) :
    let G0 := actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
    (∀ η : ℝ → A,(∀ t∈Icc (0:ℝ) 1,ContinuousAt η t) →
      (∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E4) 1 (src ∘ η) t) →
      ambientPathLength (𝓡 4) (incomingGlobalTensor x d S hn) (range up) (up (η 0)) (up (η 1))
        (∫ t in (0:ℝ)..1,ambientSpeed 𝓘(ℝ,E4) G0 (src ∘ η) t)) ∧
    (∀ η : ℝ → A,(∀ t∈Icc (0:ℝ) 1,ContinuousAt η t) →
      (∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (up ∘ η) t) →
      ambientPathLength 𝓘(ℝ,E4) G0 (range src) (src (η 0)) (src (η 1))
        (∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) (incomingGlobalTensor x d S hn) (up ∘ η) t)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro G0
  constructor
  · intro η ct sm
    have reg : ∀ i : Fin 1,∀ t∈Icc (0:ℝ) 1,
        ContDiffAt ℝ 1 (fun s=>src (η s)) t ∨ ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (up ∘ η) t := by
      intro i t ht
      exact Or.inl (contMDiffAt_iff_contDiffAt.mp (sm t ht))
    have h := base 0 (fun _=>η) (fun _=>ct) reg (fun i=>Fin.elim0 i)
    have ph := h.2.2.2.2.2.2.1
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.zero_add,one_nsmul] at ph
    convert ph using 1
    apply intervalIntegral.integral_congr
    intro t ht
    unfold ambientSpeed ambientVelocity
    rw [mfderiv_eq_fderiv]
    rfl
  · intro η ct sm
    have h := base 0 (fun _=>η) (fun _=>ct) (fun _ t ht=>Or.inr (sm t ht)) (fun i=>Fin.elim0 i)
    have eq := h.2.2.2.2.1
    have ph := h.2.2.2.2.2.2.2
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.zero_add,one_nsmul] at eq ph
    rw [←eq] at ph
    exact ph
#print axioms incoming799_curve_receivers
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
