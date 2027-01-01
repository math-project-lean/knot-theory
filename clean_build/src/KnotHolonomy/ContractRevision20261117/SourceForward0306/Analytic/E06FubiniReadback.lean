import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06KernelReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06WeakPreservation
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeEuclideanL2
open NativeMollifiers NativeMollifierApproximation NativeCompactTestStages

def interactionCutoff (d r : ℕ) (K : Set (NativeE d)) (ε : ℝ)
    (u : ChartL2 d r) : NativeE d → NativeE r :=
  (inflatedSupport d K ε).indicator (fun x => u x)

theorem interactionCutoff_integrand (d r : ℕ) (K : Set (NativeE d)) (ε : ℝ)
    (hε : 0 < ε) (u : ChartL2 d r) (x y : NativeE d) (hx : x ∈ K) :
    mollifier d ε hε y • interactionCutoff d r K ε u (x-y) =
      mollifier d ε hε y • u (x-y) := by
  by_cases hρ : mollifier d ε hε y = 0
  · simp only [hρ,zero_smul]
  have hy : ‖y‖ < ε := by
    by_contra h
    exact hρ (mollifier_zero_of_radius d ε hε y (le_of_not_gt h))
  have hxy : x-y ∈ inflatedSupport d K ε := by
    refine ⟨(x,-y),⟨hx,?_⟩,?_⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right,norm_neg] using le_of_lt hy
    · simp only [sub_eq_add_neg]
  simp only [interactionCutoff,Set.indicator_of_mem hxy]

theorem interactionCutoff_smoothTest (d r : ℕ) (K : Set (NativeE d)) (ε : ℝ)
    (hε : 0 < ε) (u : ChartL2 d r) (x : NativeE d) (hx : x ∈ K) :
    smoothTest d r ε hε (interactionCutoff d r K ε u) x = smoothTest d r ε hε u x := by
  apply integral_congr_ae
  filter_upwards [] with y
  exact interactionCutoff_integrand d r K ε hε u x y hx

theorem interactionCutoff_integrable (d r : ℕ) (K : Set (NativeE d)) (hK : IsCompact K)
    (ε : ℝ) (u : ChartL2 d r) : Integrable (interactionCutoff d r K ε u) volume :=
  (((Lp.memLp u).locallyIntegrable (by norm_num)).integrableOn_isCompact
    (inflatedSupport_compact d K hK ε)).integrable_indicator
      (inflatedSupport_compact d K hK ε).isClosed.measurableSet

def cutoffConvolutionIntegrand (d r : ℕ) (K : Set (NativeE d)) (ε : ℝ)
    (hε : 0 < ε) (u : ChartL2 d r) (p : NativeE d × NativeE d) : NativeE r :=
  mollifier d ε hε p.2 • interactionCutoff d r K ε u (p.1-p.2)

theorem cutoffConvolutionIntegrand_integrable (d r : ℕ) (K : Set (NativeE d)) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) (u : ChartL2 d r) :
    Integrable (cutoffConvolutionIntegrand d r K ε hε u) (volume.prod volume) :=
  Integrable.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ)
    ((mollifier_smooth d ε hε).continuous.integrable_of_hasCompactSupport (mollifier_compact d ε hε))
    (interactionCutoff_integrable d r K hK ε u)

theorem pairedCutoffIntegrand_integrable (d r : ℕ) (K : Set (NativeE d)) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) (u : ChartL2 d r) (φ : testStage d r K) :
    Integrable (fun p : NativeE d × NativeE d =>
      inner ℝ (cutoffConvolutionIntegrand d r K ε hε u p) (φ.val p.1)) (volume.prod volume) := by
  have hi := cutoffConvolutionIntegrand_integrable d r K hK ε hε u
  have hm := hi.aestronglyMeasurable.inner (𝕜 := ℝ)
    (φ.property.1.continuous.comp continuous_fst).aestronglyMeasurable
  apply (hi.norm.mul_const (jetMax 0 φ)).mono' hm
  filter_upwards [] with p
  have hb : ‖φ.val p.1‖ ≤ jetMax 0 φ := by
    simpa only [norm_iteratedFDeriv_zero] using stage_global_jet_bound d r K hK φ 0 0 (le_refl 0) p.1
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

theorem pairedCutoff_fubini (d r : ℕ) (K : Set (NativeE d)) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) (u : ChartL2 d r) (φ : testStage d r K) :
    (∫ x : NativeE d, ∫ y : NativeE d,
      inner ℝ (mollifier d ε hε y • interactionCutoff d r K ε u (x-y)) (φ.val x)) =
    ∫ y : NativeE d, ∫ x : NativeE d,
      inner ℝ (mollifier d ε hε y • interactionCutoff d r K ε u (x-y)) (φ.val x) :=
  integral_integral_swap (pairedCutoffIntegrand_integrable d r K hK ε hε u φ)

#print axioms interactionCutoff_smoothTest
#print axioms interactionCutoff_integrable
#print axioms pairedCutoff_fubini
end NativeEuclideanL2
end KnotHolonomy.ContractRevision20261117.SourceForward0306
