import ActualBasedPiecewiseBothDirections
import GivenUpstairsRetainedRegularity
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
theorem outgoing775_prescribed_native_or_upstairs
    (hn : 0<n) (hS : S.GeometryConditions) (pos : PositiveNormalConvention S)
    (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈(S.atlas.charts p).chart.chart.source)
    (hp : (S.atlas.charts p).chart.chart a.val∈range (originalCollarAmbient x d S.completion true))
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (deck : originalOutgoingDeckMetricInvariant x d n hn g) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∃ r : ℝ,0<r ∧ ∃ U : Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
    ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
    ∃ H : ∀ q,(E q).val.val.2∉range (capBranchInclusion x d n) ∧
      origPunctPos q∈OffAxisSource n (S.atlas.charts p).chart ∧
      originalCollarAmbient x d S.completion true (E q).val.val.1=
        uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q),
    ∀ β : ℝ,
    let A := {q | (E q).val.val.1.2.val < β}
    let ret : A → retainedOriginalComplementOpen x d S.completion β := fun q =>
      outgoing755_retainedPoint x d S.completion n β (E q.val).val (H q.val).1 q.property
    let up : A → CapFilledCarrier x d n := fun q=>(E q.val).val.val.2
    ∀ gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion),
    ActualSameCapMetricRestrictions x d n S hn g β gX →
    ∀ (N : ℕ) (η : Fin (N+1) → ℝ → A),
    (∀ i t,t∈Icc (0:ℝ) 1 → ContinuousAt (η i) t) →
    (∀ i t,t∈Icc (0:ℝ) 1 →
      ContDiffAt ℝ 1 (fun s=>origPunctPos (η i s).val) t ∨
      ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 (up ∘ η i) t) →
    (∀ i : Fin N,η i.castSucc 1=η i.succ 0) →
    let y := fun i t=>origPunctPos (η i t).val
    let L := fun i=>∫ t in (0:ℝ)..1,Real.sqrt (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
      (y i t) (deriv (y i) t) (deriv (y i) t))
    (∀ i t,t∈Icc (0:ℝ) 1 → ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (ret ∘ η i) t) ∧
    (∀ i t,t∈Icc (0:ℝ) 1 → ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 (up ∘ η i) t) ∧
    (∀ i t,t∈Icc (0:ℝ) 1 → ∀ u v : ℝ,
      actualRetainedMetricTensor x d n S β (ret (η i t))
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (ret ∘ η i) t u) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (ret ∘ η i) t v)=
      actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
        (y i t) (fderiv ℝ (y i) t u) (fderiv ℝ (y i) t v)) ∧
    (∑ i,∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) (actualRetainedMetricTensor x d n S β) (ret ∘ η i) t)=∑ i,L i ∧
    (∑ i,∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g (up ∘ η i) t)=∑ i,L i ∧
    ambientPathLength (𝓡 4) (actualRetainedMetricTensor x d n S β) (range ret)
      (ret (η 0 0)) (ret (η (Fin.last N) 1)) (∑ i,L i) ∧
    ambientPathLength (𝓡∂ 4) g (range up) (up (η 0 0)) (up (η (Fin.last N) 1)) (∑ i,L i) ∧
    ambientPathLength 𝓘(ℝ,Model 4) (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
      (range (fun q : A=>origPunctPos q.val)) (y 0 0) (y (Fin.last N) 1) (∑ i,L i) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨r,hr,U,hU,E,H,base⟩ := outgoing775_based_piecewise_both_directions x d n S hn hS pos p a ha hp g deck
  refine ⟨r,hr,U,hU,E,H,?_⟩
  intro β A ret up gX res N η ct reg adj
  apply base β gX res N η ct _ adj
  intro i t ht
  rcases reg i t ht with h|h
  · exact Or.inl h
  · apply Or.inr
    have mem (s) : up (η i s)∈originalOutgoingOrdinaryUpstairsOpen x d n := by
      constructor
      · rw [originalOutgoingPuncture_range_readback]
        exact (H (η i s).val).1
      · have hh := (capAttachmentCapPoint x d (E (η i s).val).val.val.1).property
        change (capAttachmentCapPoint x d (E (η i s).val).val.val.1).val∈Metric.ball (0:E4) 1 at hh
        change ‖(capBranchedProjection x d n (E (η i s).val).val.val.2).val‖<1
        rw [(E (η i s).val).val.property]
        simpa only [Metric.mem_ball,dist_zero_right] using hh
    let c : ℝ → originalOutgoingOrdinaryUpstairsOpen x d n := fun s=>⟨up (η i s),mem s⟩
    apply outgoing775_given_upstairs_to_retained_C1 x d n S hn β c (ret ∘ η i) _ t h
    intro s
    have value : originalOutgoingOrdinaryProjection x d n (c s)=
        (⟨capAttachmentCapPoint x d (E (η i s).val).val.val.1,
          actualOutgoingFilledRegularCap x d n (E (η i s).val).val (H (η i s).val).1⟩ : outgoingComplementOpen x d) := by
      apply Subtype.ext
      apply Subtype.ext
      exact (E (η i s).val).val.property
    rw [value]
    exact outgoing755_literal_cap_retained_post x d S.completion n β (E (η i s).val).val (H (η i s).val).1 (η i s).property
#print axioms outgoing775_prescribed_native_or_upstairs
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
