import ActualBasedNativeSlots
import GivenOriginalPathCosts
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
set_option maxHeartbeats 8000000
theorem outgoing775_based_three_lengths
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
    ∀ η : ℝ → A,
    (∀ t∈Icc (0:ℝ) 1,ContinuousAt η t) →
    let y := fun t=>origPunctPos (η t).val
    (∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ 1 y t) →
    let L := ∫ t in (0:ℝ)..1,Real.sqrt (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
      (y t) (deriv y t) (deriv y t))
    (∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (ret ∘ η) t) ∧
    (∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 (up ∘ η) t) ∧
    (∀ t∈Icc (0:ℝ) 1,∀ u v : ℝ,
      actualRetainedMetricTensor x d n S β (ret (η t))
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (ret ∘ η) t u) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (ret ∘ η) t v)=
      actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
        (y t) (fderiv ℝ y t u) (fderiv ℝ y t v)) ∧
    (∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) (actualRetainedMetricTensor x d n S β) (ret ∘ η) t)=L ∧
    (∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g (up ∘ η) t)=L ∧
    ambientPathLength (𝓡 4) (actualRetainedMetricTensor x d n S β) (range ret) (ret (η 0)) (ret (η 1)) L ∧
    ambientPathLength (𝓡∂ 4) g (range up) (up (η 0)) (up (η 1)) L ∧
    ambientPathLength 𝓘(ℝ,Model 4) (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
      (range (fun q : A=>origPunctPos q.val)) (y 0) (y 1) L := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨r,hr,U,hU,E,H,base⟩ := outgoing775_based_native_slots x d n S hn hS pos p a ha hp
  refine ⟨r,hr,U,hU,E,H,?_⟩
  intro β A ret up gX res η ct y hy L
  have rr : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (ret ∘ η) t :=
    fun t ht=>(base β η t (ct t ht)).1.mp (hy t ht)
  have slot := fun t ht=>(base β η t (ct t ht)).2 (hy t ht)
  let o : ℝ → outgoingComplementOpen x d := fun t=>
    ⟨capAttachmentCapPoint x d (E (η t).val).val.val.1,
      actualOutgoingFilledRegularCap x d n (E (η t).val).val (H (η t).val).1⟩
  have cup : ∀ t∈Icc (0:ℝ) 1,ContinuousAt (up ∘ η) t := by
    intro t ht
    have e := E.continuous.continuousAt.comp (continuous_subtype_val.continuousAt.comp (ct t ht))
    exact continuous_snd.continuousAt.comp (continuous_subtype_val.continuousAt.comp (continuous_subtype_val.continuousAt.comp e))
  have proj : capBranchedProjection x d n ∘ (up ∘ η)=actualOutgoingClosedBallPoint x d ∘ o := by
    funext t
    exact Subtype.ext (E (η t).val).val.property
  have post (t) : outgoingComplementInclusion x d S.completion (o t)=
      retainedOriginalComplementInclusion x d S.completion β ((ret ∘ η) t) :=
    outgoing755_literal_cap_retained_post x d S.completion n β (E (η t).val).val (H (η t).val).1 (η t).property
  obtain ⟨ur,eq⟩ := outgoing775_given_paths_same_length x d n S hn β g deck (up ∘ η) o (ret ∘ η)
    (fun t=>(H (η t).val).1) cup proj post gX res rr
  have len : (∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) (actualRetainedMetricTensor x d n S β) (ret ∘ η) t)=L := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t∈Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    exact congrArg Real.sqrt (slot t ht' 1 1)
  have ulen := eq.trans len
  refine ⟨rr,ur,slot,len,ulen,?_,?_,?_⟩
  · rw [←len]
    exact .leg (ret ∘ η) rr (fun t _=>⟨η t,rfl⟩)
  · rw [←ulen]
    exact .leg (up ∘ η) ur (fun t _=>⟨η t,rfl⟩)
  · have nat := ambientPathLength.leg (I:=𝓘(ℝ,Model 4))
      (G:=actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
      (U:=range (fun q : A=>origPunctPos q.val)) y (fun t ht=>(hy t ht).contMDiffAt) (fun t _=>⟨η t,rfl⟩)
    convert nat using 1
    simp only [ambientSpeed,ambientVelocity,native739_velocity_identity,y]
    rfl
#print axioms outgoing775_based_three_lengths
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
