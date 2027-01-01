import Outgoing756LocalizedAverage
import Outgoing756ContinuousDescent
import Outgoing756PhysicalBound
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricDeck001

open KnotHolonomy.ContractRevision20261109
open SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceCapFilledCompact SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod


theorem outgoing756_native_neighborhood_sensor (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) (y : ClosedBall4)
    (U : Set ClosedBall4) (hU : IsOpen U) (hy : y∈U)
    (g : ∀ _q : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ (_pos : ∀ q v,v≠0 → 0<g q v v)
      (_cg : Continuous (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2)),
    ∃ (F : CapFilledCarrier x d n → ℝ) (f : ClosedBall4 → ℝ) (C : Set ClosedBall4) (K : ℝ),
      ContMDiff (𝓡∂ 4) 𝓘(ℝ,ℝ) ∞ F ∧ Continuous f ∧
      (∀ q,f (capBranchedProjection x d n q)=F q) ∧
      (∀ q,F (capFilledPositiveDeck x d n q)=F q) ∧
      f y=0 ∧ IsCompact C ∧ C⊆U ∧ (∀ q∉C,f q=1) ∧ 0<K ∧
      ∀ q v,abs (α:=ℝ) (mfderiv (𝓡∂ 4) 𝓘(ℝ,ℝ) F q v) ≤ K*Real.sqrt (g q v v) := by
  classical
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro pos cg
  obtain ⟨a,rfl⟩ := SourceCapProjectionMatchingNeighborhood.capBranchedProjection_surjective x d n y
  obtain ⟨F,Q,sF,inv,fa,hQ,subQ,out⟩ := outgoing756_localized_average x d n hn a U hU hy
  obtain ⟨f,cf,pull⟩ := outgoing756_continuous_descent x d n hn F sF.continuous inv
  obtain ⟨K,hK,bd⟩ := outgoing756_physical_bound x d n hn g pos cg F sF
  refine ⟨F,f,capBranchedProjection x d n '' Q,K,sF,cf,pull,inv,?_,
    hQ.image (capBranchedProjection_continuous x d n),Set.image_subset_iff.mpr subQ,?_,hK,bd⟩
  · rw [pull,fa]
  · intro z hz
    obtain ⟨q,rfl⟩ := SourceCapProjectionMatchingNeighborhood.capBranchedProjection_surjective x d n z
    rw [pull]
    exact out q (fun h=>hz ⟨q,h,rfl⟩)
#print axioms outgoing756_native_neighborhood_sensor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
