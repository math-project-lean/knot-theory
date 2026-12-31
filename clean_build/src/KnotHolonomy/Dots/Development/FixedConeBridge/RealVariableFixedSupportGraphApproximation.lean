import KnotHolonomy.Dots.Development.FixedConeBridge.RealVariableCompactGraphApproximation
import KnotHolonomy.Dots.Development.FixedConeBridge.VariableFixedSupportGraphApproximation

/-! Actual real compact smooth approximation of the entire weak variable graph
when the displayed genuine compact plateau fixes the input. The full output is
identified by the proved distributional uniqueness argument; no support or
vanishing-commutator assumption is imposed on that output. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.EuclideanDirac
open SU2OneForm SpatialHessian

/-- Genuine real compact Schwartz fields approximate both original graph
coordinates of the actual complexified real variable operator. -/
theorem exists_real_variable_compact_weak_graph_sequence_of_fixed_value
    (chi : 𝓢(Spatial, ℂ)) (hchi : HasCompactSupport (chi : Spatial → ℂ))
    (a : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (hm : (∫ x : Spatial, k x) = 1)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (helim : Tendsto e atTop (𝓝 0))
    (u g : SpatialL2)
    (hg : variableDistributionOperator (fun j => complexifiedSchwartzCoefficient (a j))
      (complexifiedSchwartzCoefficient b) (u : 𝓢'(Spatial, ComplexForm)) =
        (g : 𝓢'(Spatial, ComplexForm))) (hfix : schwartzL2Product chi u = u) :
    ∃ f : ℕ → 𝓢(Spatial, RealForm),
      (∀ n, HasCompactSupport (f n : Spatial → RealForm)) ∧
      (∀ n, tsupport (f n) ⊆ tsupport chi) ∧
      Tendsto (fun n => ((f n).toLp 2 volume,realVariableSchwartzOutput a b (f n))) atTop
        (𝓝 (spatialRealRecoveryL2 u,spatialRealRecoveryL2 g)) := by
  obtain ⟨f,hc,hs,ht⟩ := exists_variable_compact_weak_graph_sequence_of_fixed_value
    chi hchi (fun j => complexifiedSchwartzCoefficient (a j))
    (complexifiedSchwartzCoefficient b) k hk hm e he helim u g hg hfix
  refine ⟨fun n => spatialRealRecoverySchwartz (f n),
    fun n => spatialRealRecoverySchwartz_compact (f n) (hc n),
    fun n => (spatialRealRecoverySchwartz_tsupport (f n)).trans (hs n),?_⟩
  have hcont : Continuous (fun p : SpatialL2 × SpatialL2 =>
      (spatialRealRecoveryL2 p.1,spatialRealRecoveryL2 p.2)) := by fun_prop
  have h := (hcont.tendsto _).comp ht
  simpa only [Function.comp_def,spatialRealRecoverySchwartz_value,
    realVariableSchwartzOutput_recovery] using h

end KnotHolonomy.Dots.Development.FixedConeBridge
