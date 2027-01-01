import Incoming727AnyOpenTwoSided
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceOpenInclusionSmooth001
universe u
theorem originalIncoming727_actual_length_sequence (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n:ℕ} {omega:ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hS : S.GeometryConditions) (hn:0<n)
    (U : Set incomingCapBall) (op : IsOpen U)
    (a b : incomingCapBall) (ha : a∉incomingCapDivisor) (hb : b∉incomingCapDivisor)
    (l : ℝ) (path : ambientPathLength 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) U a b l) :
    ∃ L : ℕ → ℝ,
      (∀ j,ambientPathLength 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) (U \ incomingCapDivisor) a b (L j)) ∧
      (∀ j,|L j-l|<1/((j:ℝ)+1)) ∧ Tendsto L atTop (𝓝 l) := by
  have h (j : ℕ) := originalIncoming727_anyOpenTwoSided x d S hS hn U op a b ha hb l path
    (1/((j:ℝ)+1)) (by positivity)
  choose L paths bd using h
  refine ⟨L,paths,bd,?_⟩
  apply Metric.tendsto_atTop.mpr
  intro ε he
  have hn : ∀ᶠ j : ℕ in atTop, (1:ℝ)/((j:ℝ)+1)<ε :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const he
  obtain ⟨N,hN⟩ := eventually_atTop.mp hn
  refine ⟨N,?_⟩
  intro j hj
  rw [Real.dist_eq]
  exact (bd j).trans (hN j hj)
#print axioms originalIncoming727_actual_length_sequence
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
