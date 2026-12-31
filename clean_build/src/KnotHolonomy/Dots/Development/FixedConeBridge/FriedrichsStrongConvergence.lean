import KnotHolonomy.Dots.Development.EuclideanDirac.VariableDistribution
import KnotHolonomy.Dots.Development.EuclideanDirac.MollifierConvergence
import KnotHolonomy.Dots.Development.EuclideanDirac.ConvolutionH1

/-! Strong convergence of the actual variable-coefficient Friedrichs error.
The already proved uniform derivative-kernel estimate extends convergence
from the genuine dense Schwartz core to every actual spatial L2 class.
No regularity assumption on that L2 class is introduced. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv Topology

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.EuclideanDirac
open SU2OneForm SpatialHessian

/-- The literal derivative-kernel error, bundled using its exact L2 identity. -/
def friedrichsRemainderCLM
    (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (v : Spatial) :
    SpatialL2 →L[ℂ] SpatialL2 :=
  (matrixL2Multiplier a.toBoundedContinuousFunction).comp
      (schwartzConvolutionCLM (∂_{v} k) (schwartz_lineDeriv_compact k hk v)) -
    (schwartzConvolutionCLM (∂_{v} k) (schwartz_lineDeriv_compact k hk v)).comp
      (matrixL2Multiplier a.toBoundedContinuousFunction) +
    (schwartzConvolutionCLM k hk).comp
      (matrixL2Multiplier (∂_{v} a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm)).toBoundedContinuousFunction)

theorem friedrichsRemainderCLM_apply
    (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (v : Spatial) (u : SpatialL2) :
    friedrichsRemainderCLM a k hk v u = derivativeKernelSum a k v u := by
  have he := derivativeKernelSum_L2_identity a k hk v u
  simp only [friedrichsRemainderCLM, add_apply,
    sub_apply, ContinuousLinearMap.comp_apply, schwartzConvolutionCLM_apply]
  rw [← he]
  abel

/-- On the actual H1 carrier the commutator has its usual derivative form. -/
theorem friedrichsRemainder_on_H1
    (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (v : Spatial) (u : SpatialH1) :
    derivativeKernelSum a k v (EuclideanDerivatives.value u) =
      matrixL2Multiplier a.toBoundedContinuousFunction
        (schwartzConvolutionL2 k (EuclideanDerivatives.derivative v u)) -
      schwartzConvolutionL2 k
        (matrixL2Multiplier a.toBoundedContinuousFunction (EuclideanDerivatives.derivative v u)) := by
  apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
    (F := ComplexForm) (μ := (volume : Measure Spatial)) (p := 2))
  change (derivativeKernelSum a k v (EuclideanDerivatives.value u) : 𝓢'(Spatial, ComplexForm)) = _
  rw [← matrix_friedrichs_commutator a k hk v (EuclideanDerivatives.value u),
    distributionConvolution_derivative, ← EuclideanDerivatives.derivative_is_weakDerivative,
    ← schwartzConvolutionL2_distribution k hk (EuclideanDerivatives.derivative v u),
    ← matrixL2Multiplier_distribution,
    ← matrixL2Multiplier_distribution,
    ← schwartzConvolutionL2_distribution k hk]
  exact ((Lp.toTemperedDistributionCLM ComplexForm volume 2).map_sub _ _).symm

private theorem uniform_dense_zero
    (T : ℕ → SpatialL2 →L[ℂ] SpatialL2) (C : ℝ)
    (hC : ∀ n u, ‖T n u‖ ≤ C * ‖u‖)
    (hcore : ∀ f : 𝓢(Spatial, ComplexForm),
      Tendsto (fun n => T n (f.toLp 2 volume)) atTop (𝓝 0)) (u : SpatialL2) :
    Tendsto (fun n => T n u) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  let D : ℝ := max C 0 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hCD : C ≤ D := by dsimp [D]; linarith [le_max_left C 0]
  have hdense := SchwartzMap.denseRange_toLpCLM (E := Spatial) (F := ComplexForm)
    (p := 2) (μ := volume) (by simp)
  obtain ⟨f, hf⟩ := hdense.exists_dist_lt u (show 0 < e / (2 * D) by positivity)
  have hf' : ‖u - f.toLp 2 volume‖ < e / (2 * D) := by
    simpa only [dist_eq_norm, SchwartzMap.toLpCLM_apply] using hf
  have ht := Metric.tendsto_nhds.mp (hcore f) (e / 2) (by positivity)
  filter_upwards [ht] with n hn
  have hs : ‖T n (u - f.toLp 2 volume)‖ < e / 2 := by
    calc
      _ ≤ C * ‖u - f.toLp 2 volume‖ := hC n _
      _ ≤ D * ‖u - f.toLp 2 volume‖ := mul_le_mul_of_nonneg_right hCD (norm_nonneg _)
      _ < D * (e / (2 * D)) := mul_lt_mul_of_pos_left hf' hD
      _ = e / 2 := by field_simp
  have hx : T n u = T n (u - f.toLp 2 volume) + T n (f.toLp 2 volume) := by
    rw [← map_add, sub_add_cancel]
  rw [dist_zero_right] at hn ⊢
  rw [hx]
  exact (norm_add_le _ _).trans_lt (by linarith)

set_option maxHeartbeats 600000 in
/-- The actual matrix Friedrichs commutator tends strongly to zero on all L2. -/
theorem friedrichsRemainder_tendsto_zero
    (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k)
    (hm : (∫ x : Spatial, k x) = 1) (v : Spatial)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (helim : Tendsto e atTop (𝓝 0))
    (u : SpatialL2) :
    Tendsto (fun n => derivativeKernelSum a (rescaledSchwartz (e n) (he n) k hk) v u)
      atTop (𝓝 0) := by
  let T : ℕ → SpatialL2 →L[ℂ] SpatialL2 := fun n =>
    friedrichsRemainderCLM a (rescaledSchwartz (e n) (he n) k hk)
      (rescaledKernel_compact (e n) (he n) k hk) v
  let C : ℝ := (schwartzMatrixLipschitzConstant a : ℝ) *
      (∫ z : Spatial, ‖(∂_{v} k : 𝓢(Spatial, ℂ)) z‖ * ‖z‖) +
    (∫ z : Spatial, ‖k z‖) *
      ‖(∂_{v} a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm)).toBoundedContinuousFunction‖
  have hbound : ∀ n w, ‖T n w‖ ≤ C * ‖w‖ := by
    intro n w
    rw [show T n w = derivativeKernelSum a (rescaledSchwartz (e n) (he n) k hk) v w
      from friedrichsRemainderCLM_apply _ _ _ _ _]
    exact scaled_derivativeKernelSum_bound a k hk (e n) (he n) v w
  have hcore : ∀ f : 𝓢(Spatial, ComplexForm),
      Tendsto (fun n => T n (f.toLp 2 volume)) atTop (𝓝 0) := by
    intro f
    let d : SpatialL2 := EuclideanDerivatives.derivative v (EuclideanSchwartzCore.lift f)
    let A : SpatialL2 →L[ℂ] SpatialL2 := matrixL2Multiplier a.toBoundedContinuousFunction
    have hl := A.continuous.tendsto d |>.comp
      (normalized_rescaledConvolution_tendsto k hk hm d e he helim)
    have hr := normalized_rescaledConvolution_tendsto k hk hm (A d) e he helim
    have hh := hl.sub hr
    have hid : ∀ n, T n (f.toLp 2 volume) =
        A (schwartzConvolutionL2 (rescaledSchwartz (e n) (he n) k hk) d) -
        schwartzConvolutionL2 (rescaledSchwartz (e n) (he n) k hk) (A d) := by
      intro n
      rw [show T n (f.toLp 2 volume) = derivativeKernelSum a
          (rescaledSchwartz (e n) (he n) k hk) v (f.toLp 2 volume)
        from friedrichsRemainderCLM_apply _ _ _ _ _]
      have hs := friedrichsRemainder_on_H1 a (rescaledSchwartz (e n) (he n) k hk)
        (rescaledKernel_compact (e n) (he n) k hk) v (EuclideanSchwartzCore.lift f)
      rw [EuclideanSchwartzCore.value_lift] at hs
      exact hs
    simpa only [hid, sub_self, Function.comp_def] using hh
  have ht := uniform_dense_zero T C hbound hcore u
  simpa only [T, friedrichsRemainderCLM_apply] using ht

/-- The full finite variable-principal error also tends strongly to zero. -/
theorem principalFriedrichsRemainder_tendsto_zero
    (a : Fin 3 → 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k)
    (hm : (∫ x : Spatial, k x) = 1)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (helim : Tendsto e atTop (𝓝 0))
    (u : SpatialL2) :
    Tendsto (fun n => principalFriedrichsRemainder a (rescaledSchwartz (e n) (he n) k hk) u)
      atTop (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ (fun j _ =>
    friedrichsRemainder_tendsto_zero (a j) k hk hm
      (EuclideanSpace.basisFun (Fin 3) ℝ j) e he helim u)
  simpa only [principalFriedrichsRemainder, Finset.sum_const_zero] using h

end KnotHolonomy.Dots.Development.FixedConeBridge
