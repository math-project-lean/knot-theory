import Incoming747CompactPhysicalBound
import Incoming738OrdinaryDual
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
universe u

theorem incoming747_native_neighborhood_sensor (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d.disk n omega)
    (hS : S.GeometryConditions) (hn : 0<n) (y : incomingCapBall)
    (U : Set incomingCapBall) (hU : IsOpen U) (hy : y∈U) :
    ∃ (f : incomingCapBall → ℝ) (C : Set incomingCapBall) (K : ℝ),
      Continuous f ∧ IsCompact C ∧ C⊆U ∧ f y=0 ∧ (∀ q∉C,f q=1) ∧ 0<K ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : SourceActualTwoCapComplement.incomingComplementOpen => f q.val) ∧
      ∀ q v,abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ)
        (fun q : SourceActualTwoCapComplement.incomingComplementOpen => f q.val) q v) ≤
        K*Real.sqrt (SourceActualIncomingMetricDescent001.incomingDownstairsTensor x d S hn q v v) := by
  obtain ⟨a,ha⟩ := incomingNativeBallMap_surjective n hn y
  obtain ⟨F,Q,sF,inv,fa,hQ,subQ,oF⟩ := incoming747_localized_average n hn a U hU (by rwa [ha])
  obtain ⟨K,hK,bd⟩ := incoming747_compact_physical_bound x d S hS hn F sF Q hQ oF
  obtain ⟨df,cf,pull⟩ := incoming738_continuous_descent n hn F sF.continuous inv
  obtain ⟨sm,down⟩ := incoming738_ordinary_dual_transfer x d S hn F df sF pull K bd
  refine ⟨df,incomingNativeBallMap n '' Q,K,cf,hQ.image (incomingNativeBallMap n).continuous,?_,?_,?_,hK,sm,down⟩
  · exact Set.image_subset_iff.mpr subQ
  · rw [←ha,pull,fa]
  · intro z hz
    obtain ⟨q,rfl⟩ := incomingNativeBallMap_surjective n hn z
    rw [pull]
    exact oF q (fun hq=>hz ⟨q,hq,rfl⟩)
#print axioms incoming747_native_neighborhood_sensor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
