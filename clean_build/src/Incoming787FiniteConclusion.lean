import Incoming787ThreeConclusion
import Incoming787GivenNativeRegularity
import HistoricalExistingFiniteJoin
import GivenOriginalPathCosts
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
def incoming787FiniteConclusion (hn : 0<n) (p : Completion.Surface d.disk) (β : ℝ)
    {A : Type*} (ret : A → retainedOriginalComplementOpen x d S.completion β)
    (up : A → incomingCapBall) (src : A → E4) (N : ℕ) (η : Fin (N+1) → ℝ → A) : Prop :=
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let y := fun i t=>src (η i t)
    let L := fun i=>∫ t in (0:ℝ)..1,Real.sqrt (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
      (y i t) (deriv (y i) t) (deriv (y i) t))
    (∀ i t,t∈Icc (0:ℝ) 1 → ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (ret ∘ η i) t) ∧
    (∀ i t,t∈Icc (0:ℝ) 1 → ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (up ∘ η i) t) ∧
    (∀ i t,t∈Icc (0:ℝ) 1 → ∀ u v : ℝ,
      actualRetainedMetricTensor x d n S β (ret (η i t))
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (ret ∘ η i) t u) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (ret ∘ η i) t v)=
      actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
        (y i t) (fderiv ℝ (y i) t u) (fderiv ℝ (y i) t v)) ∧
    (∑ i,∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) (actualRetainedMetricTensor x d n S β) (ret ∘ η i) t)=∑ i,L i ∧
    (∑ i,∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) (incomingGlobalTensor x d S hn) (up ∘ η i) t)=∑ i,L i ∧
    ambientPathLength (𝓡 4) (actualRetainedMetricTensor x d n S β) (range ret)
      (ret (η 0 0)) (ret (η (Fin.last N) 1)) (∑ i,L i) ∧
    ambientPathLength (𝓡 4) (incomingGlobalTensor x d S hn) (range up) (up (η 0 0)) (up (η (Fin.last N) 1)) (∑ i,L i) ∧
    ambientPathLength 𝓘(ℝ,Model 4) (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
      (range src) (y 0 0) (y (Fin.last N) 1) (∑ i,L i)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
