import ExactR013BasedPathLengths
import ActualSignedInversePieces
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
def Outgoing794Posting (p:Completion.Surface d.disk) (a:axisPlane) (r:ℝ) (U:Set (ActualOutgoingFilledSeam x d n)) (E:punctBox (a:=a) (R:=r) ≃ₜ U):Prop:=
    ∀ q,(E q).val.val.2∉range (capBranchInclusion x d n) ∧
      origPunctPos q∈OffAxisSource n (S.atlas.charts p).chart ∧
      originalCollarAmbient x d S.completion true (E q).val.val.1=
        uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q)

def Outgoing794Forward (hn:0<n) (p:Completion.Surface d.disk) (a:axisPlane) (r:ℝ) (U:Set (ActualOutgoingFilledSeam x d n)) (E:punctBox (a:=a) (R:=r) ≃ₜ U) (H:Outgoing794Posting x d n S p a r U E) (g:∀ _z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (gamma:ℝ):Prop:=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
    let β := gamma;
    let A := {q | (E q).val.val.1.2.val < β}
    let ret : A → retainedOriginalComplementOpen x d S.completion β := fun q =>
      outgoing755_retainedPoint x d S.completion n β (E q.val).val (H q.val).1 q.property
    let up : A → CapFilledCarrier x d n := fun q=>(E q.val).val.val.2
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
      (range (fun q : A=>origPunctPos q.val)) (y 0 0) (y (Fin.last N) 1) (∑ i,L i)

def Outgoing794Inverse (hn:0<n) (p:Completion.Surface d.disk) (a:axisPlane) (r:ℝ) (U:Set (ActualOutgoingFilledSeam x d n)) (E:punctBox (a:=a) (R:=r) ≃ₜ U) (H:Outgoing794Posting x d n S p a r U E) (g:∀ _z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (gamma:ℝ):Prop:=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
    let β := gamma;
    let A := {q | (E q).val.val.1.2.val < β}
    let ret : A → retainedOriginalComplementOpen x d S.completion β := fun q =>
      outgoing755_retainedPoint x d S.completion n β (E q.val).val (H q.val).1 q.property
    let up : A → CapFilledCarrier x d n := fun q=>(E q.val).val.val.2
    ∀ N : ℕ,
    let B : Set U := {v | v.val.val.1.2.val < β}
    let F := restricted755_homeomorph E B
    ∀ ζ : Fin (N+1) → ℝ → B,
    let η := fun i t=>F.symm (ζ i t)
    (∀ i t,t∈Icc (0:ℝ) 1 → ContinuousAt (ζ i) t) →
    (∀ i t,t∈Icc (0:ℝ) 1 →
      ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 (fun s=>(ζ i s).val.val.val.2) t) →
    (∀ i : Fin N,ζ i.castSucc 1=ζ i.succ 0) →
    let y := fun i t=>origPunctPos (η i t).val
    let L := fun i=>∫ t in (0:ℝ)..1,Real.sqrt (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
      (y i t) (deriv (y i) t) (deriv (y i) t))
    (∀ i t,up (η i t)=(ζ i t).val.val.val.2) ∧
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
      (range (fun q : A=>origPunctPos q.val)) (y 0 0) (y (Fin.last N) 1) (∑ i,L i)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
