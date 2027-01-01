import Incoming787ThreePathLengths
import Incoming787FiniteConclusion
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
open SourceActualIncomingGlobalMetric001
open SourceActualIncomingMetricRestriction001 SourceActualIncomingNativeCapGauge001
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
theorem incoming787_based_piecewise_both_directions
    (hn : 0<n) (hS : S.GeometryConditions) (pos : PositiveNormalConvention S)
    (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈(S.atlas.charts p).chart.chart.source)
    (hp : (S.atlas.charts p).chart.chart a.val∈range (originalCollarAmbient x d S.completion false))
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∃ r : ℝ,0<r ∧ ∃ U : Set (IncomingNativeFilledSeam x d n),IsOpen U ∧
    ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
    ∃ H : ∀ q,(E q).val.val.2≠0 ∧
      origPunctPos q∈OffAxisSource n (S.atlas.charts p).chart ∧
      originalCollarAmbient x d S.completion false (E q).val.val.1=
        uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q),
    ∀ β : ℝ,
    let A := {q | (E q).val.val.1.2.val < β}
    let ret : A → retainedOriginalComplementOpen x d S.completion β := fun q =>
      incoming755_retainedPoint x d S.completion n β (E q.val).val (H q.val).1 q.property
    let up : A → incomingCapBall := fun q=>incoming773LiftPoint x d n (E q.val).val
    ∀ gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion),
    ActualSameCapMetricRestrictions x d n S hn g β gX →
    ∀ (N : ℕ) (η : Fin (N+1) → ℝ → A),
    (∀ i t,t∈Icc (0:ℝ) 1 → ContinuousAt (η i) t) →
    (∀ i t,t∈Icc (0:ℝ) 1 →
      ContDiffAt ℝ 1 (fun s=>origPunctPos (η i s).val) t ∨
      ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (ret ∘ η i) t) →
    (∀ i : Fin N,η i.castSucc 1=η i.succ 0) →
    incoming787FiniteConclusion x d n S hn p β ret up (fun q : A=>origPunctPos q.val) N η := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨r,hr,U,hU,E,H,base⟩ := incoming787_based_three_lengths x d n S hn hS pos p a ha hp g
  refine ⟨r,hr,U,hU,E,H,?_⟩
  intro β A ret up gX res N η ct reg adj
  dsimp only [incoming787FiniteConclusion]
  let y := fun i t=>origPunctPos (η i t).val
  let L := fun i=>∫ t in (0:ℝ)..1,Real.sqrt (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
    (y i t) (deriv (y i) t) (deriv (y i) t))
  have hy (i) (t) (ht : t∈Icc (0:ℝ) 1) : ContDiffAt ℝ 1 (y i) t := by
    rcases reg i t ht with h|h
    · exact h
    · exact (incoming787_given_native_C1_iff x d n S hn p a r U E H β (η i) t (ct i t ht)).mpr h
  have piece (i) := base β gX res (η i) (ct i) (hy i)
  refine ⟨fun i=>(piece i).1,fun i=>(piece i).2.1,fun i=>(piece i).2.2.1,?_,?_,?_,?_,?_⟩
  · exact Finset.sum_congr rfl (fun i _=>(piece i).2.2.2.1)
  · exact Finset.sum_congr rfl (fun i _=>(piece i).2.2.2.2.1)
  · exact finite739_existing_ambient_join (𝓡 4) (actualRetainedMetricTensor x d n S β) (range ret)
      N (fun i=>ret (η i 0)) (fun i=>ret (η i 1)) L
      (fun i=>(piece i).2.2.2.2.2.1) (fun i=>congrArg ret (adj i))
  · exact finite739_existing_ambient_join (𝓡 4) (incomingGlobalTensor x d S hn) (range up)
      N (fun i=>up (η i 0)) (fun i=>up (η i 1)) L
      (fun i=>(piece i).2.2.2.2.2.2.1) (fun i=>congrArg up (adj i))
  · exact finite739_existing_ambient_join 𝓘(ℝ,Model 4)
      (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
      (range (fun q : A=>origPunctPos q.val)) N (fun i=>y i 0) (fun i=>y i 1) L
      (fun i=>(piece i).2.2.2.2.2.2.2) (fun i=>congrArg (fun q : A=>origPunctPos q.val) (adj i))
#print axioms incoming787_based_piecewise_both_directions
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
