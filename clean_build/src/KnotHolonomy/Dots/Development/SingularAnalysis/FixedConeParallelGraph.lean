import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeCutoffL2

/-! Genuine compact-core graph approximation for constant-physical-norm native
parallel sections. The limit lies in an actual closed graph relation, without
asserting its self-adjointness or equality with the chosen singular domain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Metric Manifold MeasureTheory Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections SU2HilbertTrace DiagonalCutoff
open KnotHolonomy.Analysis.SU2AngularConnection

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)

/-- Actual convergence in the unchanged fixed H, not merely pointwise coefficient convergence. -/
theorem cutoffValueH_tendsto (σ : ConeSmoothSection K HilbertSU2) (c : ℝ) (hc : ∀ p, ‖σ p‖ = c) :
    Tendsto (cutoffValueH K hnu z₀ σ) atTop (𝓝 (smoothZeroH K hnu z₀ σ c hc)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs : Tendsto (fun n => ‖cutoffValueH K hnu z₀ σ n - smoothZeroH K hnu z₀ σ c hc‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [cutoffValueH_error_norm_sq, zero_mul, Function.comp_def] using
      ((nativeCutoffError_value_tendsto K hnu).comp (nativeCutoffWidth_tendsto K)).mul_const (c ^ 2)
  have ht := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hs
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht

/-- Genuine output convergence of the original native B to zero in the same H. -/
theorem cutoffOutputH_tendsto (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2)
    (hσ : ∀ p, hilbertNativeAdjointConnection (𝓡 3) A hA σ p = 0)
    (c : ℝ) (hc : ∀ p, ‖σ p‖ = c) :
    Tendsto (cutoffOutputH K hnu z₀ A hA hreg σ) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs : Tendsto (fun n => ‖cutoffOutputH K hnu z₀ A hA hreg σ n‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [cutoffOutputH_norm_sq K hnu z₀ A hA hreg σ hσ c hc, zero_mul, Function.comp_def] using
      ((nativeEnergy_tendsto_zero K hnu z₀).comp (nativeCutoffWidth_tendsto K)).mul_const (c ^ 2)
  have ht := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hs
  simpa only [sub_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht

/-- Actual compact-core graph admission with output zero; no larger extension is identified. -/
theorem smoothParallel_mem_closedCompactHessianGraph
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2)
    (hσ : ∀ p, hilbertNativeAdjointConnection (𝓡 3) A hA σ p = 0)
    (c : ℝ) (hc : ∀ p, ‖σ p‖ = c) :
    (smoothZeroH K hnu z₀ σ c hc, 0) ∈ closedCompactHessianGraph K hnu z₀ A hA hreg := by
  apply mem_closure_of_tendsto
    ((cutoffValueH_tendsto K hnu z₀ σ c hc).prodMk_nhds
      (cutoffOutputH_tendsto K hnu z₀ A hA hreg σ hσ c hc))
  exact Eventually.of_forall (cutoff_pair_mem_graph K hnu z₀ A hA hreg σ)

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
