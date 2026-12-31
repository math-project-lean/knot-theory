import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceMeasureTransport
import KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalAxisCutoff
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Genuine full-source logarithmic cutoffs across the normal axis and actual
weighted value convergence on the regular source volume. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry
open SphereIntegration ReferenceConnection DiagonalCutoff
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- The genuine normal-plane cutoff on the entire original longitude/normal source. -/
def regularSourceCutoff (L : ℝ) (x : Source) : ℝ := planeCutoff L x.2

theorem regularSourceCutoff_contMDiff {L : ℝ} (hL : 0 < L) :
    ContMDiff sourceModel 𝓘(ℝ,ℝ) ∞ (regularSourceCutoff L) :=
  (planeCutoff_contDiff hL).contMDiff.comp contMDiff_snd

theorem regularSourceCutoff_range (L : ℝ) (x : Source) :
    0 ≤ regularSourceCutoff L x ∧ regularSourceCutoff L x ≤ 1 := planeCutoff_range L x.2

theorem regularSourceCutoff_eq_zero {L : ℝ} (hL : 0 < L) (x : Source)
    (hx : ‖x.2‖ ≤ Real.exp (-2*L)) : regularSourceCutoff L x = 0 := planeCutoff_eq_zero hL x.2 hx

/-- The entire source axis has a neighborhood of exact vanishing for each
positive width; no logarithm is differentiated at zero. -/
theorem regularSourceCutoff_zero_germ {L : ℝ} (hL : 0 < L) (s : Circle) :
    regularSourceCutoff L =ᶠ[𝓝 (s,(0 : E2))] 0 :=
  (planeCutoff_zero_germ hL).comp_tendsto continuous_snd.continuousAt

def regularSourceCutoffError (L : ℝ) (x : Source) : ℝ := 1-regularSourceCutoff L x

def regularSourceCutoffWidth (k : ℕ) : ℝ := (k : ℝ)+1

theorem regularSourceCutoffWidth_pos (k : ℕ) : 0 < regularSourceCutoffWidth k := by
  unfold regularSourceCutoffWidth
  positivity

theorem regularSourceCutoffWidth_tendsto : Tendsto regularSourceCutoffWidth atTop atTop := by
  apply tendsto_atTop_mono (fun k => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
  dsimp [regularSourceCutoffWidth]
  linarith

/-- Every actual integrable coefficient weight admits genuine cutoff value
convergence; only the proved null axis is omitted from the pointwise limit. -/
theorem regularSourceCutoff_weighted_error_tendsto (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K)
    (w : Source → ℝ) (hw : Integrable w (regularTubeSourceMeasure K R)) :
    Tendsto (fun k : ℕ => ∫ x, regularSourceCutoffError (regularSourceCutoffWidth k) x ^ 2 * w x
      ∂regularTubeSourceMeasure K R) atTop (𝓝 0) := by
  have hm (k : ℕ) : AEStronglyMeasurable
      (fun x => regularSourceCutoffError (regularSourceCutoffWidth k) x ^ 2 * w x) (regularTubeSourceMeasure K R) :=
    ((continuous_const.sub (regularSourceCutoff_contMDiff (regularSourceCutoffWidth_pos k)).continuous).pow 2).aestronglyMeasurable.mul
      hw.aestronglyMeasurable
  have hb (k : ℕ) (x : Source) : ‖regularSourceCutoffError (regularSourceCutoffWidth k) x ^ 2 * w x‖ ≤ ‖w x‖ := by
    rw [norm_mul]
    have he : ‖regularSourceCutoffError (regularSourceCutoffWidth k) x ^ 2‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have h := regularSourceCutoff_range (regularSourceCutoffWidth k) x
      unfold regularSourceCutoffError
      nlinarith
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he (norm_nonneg (w x))
  have hl : ∀ᵐ x ∂regularTubeSourceMeasure K R,
      Tendsto (fun k : ℕ => regularSourceCutoffError (regularSourceCutoffWidth k) x ^ 2 * w x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [regularSourceMeasure_ae_mem K hR] with x hx
    have hz : x.2 ≠ 0 := hx.2
    apply tendsto_const_nhds.congr'
    filter_upwards [regularSourceCutoffWidth_tendsto.eventually (planeCutoff_eventually_one hz)] with k hk
    simp [regularSourceCutoffError,regularSourceCutoff,hk]
  simpa using tendsto_integral_filter_of_dominated_convergence (fun x : Source => ‖w x‖)
    (Eventually.of_forall hm) (Eventually.of_forall (fun k => Eventually.of_forall (hb k))) hw.norm hl

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
