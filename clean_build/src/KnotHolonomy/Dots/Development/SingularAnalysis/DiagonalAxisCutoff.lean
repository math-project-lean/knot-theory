import KnotHolonomy.Dots.SharedGeometry
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Fresh genuine logarithmic axis cutoffs on the actual normal E2. They are
smooth across zero by a proved zero germ; no derivative of log(norm) is used there. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff
open KnotHolonomy.Dots.SharedGeometry

namespace KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff

/-- Logarithmic annulus coordinate, with transition between exp(-2L) and exp(-L). -/
def logScale (L r : ℝ) : ℝ := (Real.log r + 2 * L) / L

def radialCutoff (L r : ℝ) : ℝ := Real.smoothTransition (logScale L r)

/-- The actual scalar field is explicitly zero at the covering axis. -/
def planeCutoff (L : ℝ) (z : E2) : ℝ := if z = 0 then 0 else radialCutoff L ‖z‖

def cutoffError (L : ℝ) (z : E2) : ℝ := 1 - planeCutoff L z

theorem planeCutoff_range (L : ℝ) (z : E2) : 0 ≤ planeCutoff L z ∧ planeCutoff L z ≤ 1 := by
  by_cases hz : z = 0
  · simp [planeCutoff, hz]
  · simp only [planeCutoff, ite_eq_right hz, radialCutoff]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem planeCutoff_eq_zero {L : ℝ} (hL : 0 < L) (z : E2) (hzr : ‖z‖ ≤ Real.exp (-2 * L)) :
    planeCutoff L z = 0 := by
  by_cases hz : z = 0
  · simp [planeCutoff, hz]
  · rw [planeCutoff, ite_eq_right hz, radialCutoff]
    apply Real.smoothTransition.zero_of_nonpos
    have hl := (Real.log_le_iff_le_exp (norm_pos_iff.mpr hz)).mpr hzr
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le

theorem planeCutoff_eq_one {L : ℝ} (hL : 0 < L) (z : E2) (hzr : Real.exp (-L) ≤ ‖z‖) :
    planeCutoff L z = 1 := by
  have hn : 0 < ‖z‖ := lt_of_lt_of_le (Real.exp_pos _) hzr
  rw [planeCutoff, ite_eq_right (norm_pos_iff.mp hn), radialCutoff]
  apply Real.smoothTransition.one_of_one_le
  have hl := (Real.le_log_iff_exp_le hn).mpr hzr
  change 1 ≤ (Real.log ‖z‖ + 2 * L) / L
  apply (le_div_iff₀ hL).mpr
  linarith

/-- Literal punctured germ, used only where the logarithm and norm are differentiable. -/
theorem planeCutoff_eventually {L : ℝ} {z : E2} (hz : z ≠ 0) :
    planeCutoff L =ᶠ[𝓝 z] (fun w => radialCutoff L ‖w‖) := by
  filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds hz] with w hw
  change w ≠ 0 at hw
  simp only [planeCutoff, ite_eq_right hw]

/-- Actual zero germ across the axis; this is stronger than merely assigning a value at zero. -/
theorem planeCutoff_zero_germ {L : ℝ} (hL : 0 < L) :
    planeCutoff L =ᶠ[𝓝 (0 : E2)] (fun _ => 0) := by
  filter_upwards [Metric.ball_mem_nhds (0 : E2) (Real.exp_pos (-2 * L))] with z hz
  have hr : ‖z‖ < Real.exp (-2 * L) := by simpa only [mem_ball, dist_zero_right] using hz
  exact planeCutoff_eq_zero hL z hr.le

/-- Genuine global smoothness, including the excluded origin of the singular model. -/
theorem planeCutoff_contDiff {L : ℝ} (hL : 0 < L) : ContDiff ℝ ∞ (planeCutoff L) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    exact contDiffAt_const.congr_of_eventuallyEq (planeCutoff_zero_germ hL)
  · have hn : ContDiffAt ℝ ∞ (fun w : E2 => Real.log ‖w‖) z :=
      (contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.mpr hz)
    have hs : ContDiffAt ℝ ∞ (fun w : E2 => (Real.log ‖w‖ + 2 * L) / L) z :=
      (hn.add (contDiffAt_const (c := 2 * L))).div_const L
    have ht : ContDiffAt ℝ ∞ (fun w : E2 => radialCutoff L ‖w‖) z :=
      Real.smoothTransition.contDiffAt.comp z hs
    exact ht.congr_of_eventuallyEq (planeCutoff_eventually hz)

theorem cutoffError_contDiff {L : ℝ} (hL : 0 < L) : ContDiff ℝ ∞ (cutoffError L) :=
  contDiff_const.sub (planeCutoff_contDiff hL)

theorem cutoffError_range (L : ℝ) (z : E2) : 0 ≤ cutoffError L z ∧ cutoffError L z ≤ 1 := by
  have h := planeCutoff_range L z
  constructor <;> dsimp [cutoffError] <;> linarith

/-- The true support stays a positive distance away from the normal axis. -/
theorem planeCutoff_tsupport {L : ℝ} (hL : 0 < L) :
    tsupport (planeCutoff L) ⊆ {z : E2 | Real.exp (-2 * L) ≤ ‖z‖} := by
  apply closure_minimal
  · intro z hz
    by_contra h
    exact hz (planeCutoff_eq_zero hL z (le_of_lt (lt_of_not_ge h)))
  · exact isClosed_le continuous_const continuous_norm

/-- The error is actually compactly supported in the normal plane. -/
theorem cutoffError_hasCompactSupport {L : ℝ} (hL : 0 < L) : HasCompactSupport (cutoffError L) := by
  have hs : Function.support (cutoffError L) ⊆ closedBall (0 : E2) (Real.exp (-L)) := by
    intro z hz
    by_contra h
    have hr : Real.exp (-L) ≤ ‖z‖ := by
      simp only [mem_closedBall, dist_zero_right] at h
      exact (lt_of_not_ge h).le
    exact hz (by rw [cutoffError, planeCutoff_eq_one hL z hr, sub_self])
  exact (isCompact_closedBall (0 : E2) (Real.exp (-L))).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal hs isClosed_closedBall)

/-- Every fixed punctured point is eventually untouched; no such assertion is made at zero. -/
theorem planeCutoff_eventually_one {z : E2} (hz : z ≠ 0) :
    ∀ᶠ L : ℝ in atTop, planeCutoff L z = 1 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (-Real.log ‖z‖)] with L hL hlog
  apply planeCutoff_eq_one hL z
  rw [← Real.exp_log (norm_pos_iff.mpr hz)]
  apply Real.exp_le_exp.mpr
  linarith

end KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff
