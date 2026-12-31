import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceAxisCutoff
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceL2Extension

/-! Genuine L2 cutoff value convergence on the actual whole regular source,
with a.e. representative identities and weighted dominated convergence explicit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- Genuine Hilbert L2 norm formula on the existing whole regular-source carrier. -/
theorem wholeRegularSourceL2_norm_sq (K : Representative) (R : ℝ) (u : WholeRegularSourceL2 K R) :
    ‖u‖^2 = ∫ x, ‖u x‖^2 ∂regularTubeSourceMeasure K R := by
  calc
    ‖u‖^2 = ⟪u,u⟫_ℝ := (real_inner_self_eq_norm_sq u).symm
    _ = ∫ x, ⟪u x,u x⟫_ℝ ∂regularTubeSourceMeasure K R := L2.inner_def u u
    _ = _ := by simp only [real_inner_self_eq_norm_sq]

/-- The true bounded cutoff multiplies every actual L2 coefficient function into L2. -/
theorem regularSourceCutoff_smul_memLp (K : Representative) (R : ℝ) {L : ℝ} (hL : 0 < L)
    (F : Source → RealForm) (hF : MemLp F 2 (regularTubeSourceMeasure K R)) :
    MemLp (fun x => regularSourceCutoff L x • F x) 2 (regularTubeSourceMeasure K R) := by
  apply hF.of_le ((regularSourceCutoff_contMDiff hL).continuous.aestronglyMeasurable.smul hF.aestronglyMeasurable)
  filter_upwards with x
  change ‖regularSourceCutoff L x • F x‖ ≤ ‖F x‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (regularSourceCutoff_range L x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (regularSourceCutoff_range L x).2

/-- The actual L2 class of the cutoff product, in the existing whole source carrier. -/
def regularSourceCutoffToL2 (K : Representative) (R : ℝ) {L : ℝ} (hL : 0 < L)
    (F : Source → RealForm) (hF : MemLp F 2 (regularTubeSourceMeasure K R)) : WholeRegularSourceL2 K R :=
  (regularSourceCutoff_smul_memLp K R hL F hF).toLp (fun x => regularSourceCutoff L x • F x)

/-- Exact squared error norm is the already controlled weighted scalar cutoff integral. -/
theorem regularSourceCutoffToL2_error_norm_sq (K : Representative) (R : ℝ) {L : ℝ} (hL : 0 < L)
    (F : Source → RealForm) (hF : MemLp F 2 (regularTubeSourceMeasure K R)) :
    ‖regularSourceCutoffToL2 K R hL F hF - hF.toLp F‖^2 =
      ∫ x, regularSourceCutoffError L x ^ 2 * ‖F x‖^2 ∂regularTubeSourceMeasure K R := by
  rw [wholeRegularSourceL2_norm_sq K R]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (regularSourceCutoffToL2 K R hL F hF) (hF.toLp F),
    (regularSourceCutoff_smul_memLp K R hL F hF).coeFn_toLp,hF.coeFn_toLp] with x hsub hc hf
  change regularSourceCutoffToL2 K R hL F hF x = regularSourceCutoff L x • F x at hc
  rw [hsub,Pi.sub_apply,hc,hf]
  have he : regularSourceCutoff L x • F x - F x = -(regularSourceCutoffError L x • F x) := by
    unfold regularSourceCutoffError
    module
  rw [he,norm_neg,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

/-- Actual strong L2 value convergence for every native regular-source L2
function, with no derivative/domain conclusion hidden in the statement. -/
theorem regularSourceCutoffToL2_tendsto (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K)
    (F : Source → RealForm) (hF : MemLp F 2 (regularTubeSourceMeasure K R)) :
    Tendsto (fun k : ℕ => regularSourceCutoffToL2 K R (regularSourceCutoffWidth_pos k) F hF)
      atTop (𝓝 (hF.toLp F)) := by
  have hw : Integrable (fun x => ‖F x‖^2) (regularTubeSourceMeasure K R) :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hs : Tendsto (fun k : ℕ =>
      ‖regularSourceCutoffToL2 K R (regularSourceCutoffWidth_pos k) F hF - hF.toLp F‖^2) atTop (𝓝 0) := by
    simp_rw [regularSourceCutoffToL2_error_norm_sq]
    exact regularSourceCutoff_weighted_error_tendsto K hR _ hw
  have hn : Tendsto (fun k : ℕ =>
      ‖regularSourceCutoffToL2 K R (regularSourceCutoffWidth_pos k) F hF - hF.toLp F‖) atTop (𝓝 0) := by
    have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hs
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
