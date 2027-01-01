import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07SmoothProfile
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06PositiveWindowModels
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Filter MeasureTheory
open scoped ContDiff Topology Interval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
def cutoff (r t : ℝ) : ℝ := 1 - Real.smoothTransition ((t-r/4)/(r/4))
theorem cutoff_smooth (r : ℝ) : ContDiff ℝ ∞ (cutoff r) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
theorem cutoff_near {r t : ℝ} (hr : 0 < r) (ht : t ≤ r/4) : cutoff r t = 1 := by
  simp [cutoff,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by linarith : 0 ≤ r/4))]
theorem cutoff_away {r t : ℝ} (hr : 0 < r) (ht : r/2 ≤ t) : cutoff r t = 0 := by
  have h : 1 ≤ (t-r/4)/(r/4) := (le_div_iff₀ (by linarith : 0 < r/4)).mpr (by linarith)
  simp [cutoff,Real.smoothTransition.one_of_one_le h]
theorem cutoff_deriv_inside {r t : ℝ} (hr : 0 < r) (ht : t < r/4) : deriv (cutoff r) t = 0 := by
  have he : cutoff r =ᶠ[𝓝 t] (fun _ => (1:ℝ)) := (gt_mem_nhds ht).mono fun _ hz => cutoff_near hr (le_of_lt hz)
  rw [he.deriv_eq,deriv_const]
theorem cutoff_deriv_outside {r t : ℝ} (hr : 0 < r) (ht : r/2 < t) : deriv (cutoff r) t = 0 := by
  have he : cutoff r =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := (lt_mem_nhds ht).mono fun _ hz => cutoff_away hr (le_of_lt hz)
  rw [he.deriv_eq,deriv_const]
theorem cutoff_deriv_support {r : ℝ} (hr : 0 < r) :
    tsupport (deriv (cutoff r)) ⊆ Icc (r/4) (r/2) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  constructor
  · by_contra! h
    exact ht (cutoff_deriv_inside hr h)
  · by_contra! h
    exact ht (cutoff_deriv_outside hr h)
theorem cutoff_hasCompactDerivative {r : ℝ} (hr : 0 < r) : HasCompactSupport (deriv (cutoff r)) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (cutoff_deriv_support hr)
theorem cutoff_signed_total {r : ℝ} (hr : 0 < r) :
    ∫ t in (0 : ℝ)..r, deriv (cutoff r) t = -1 := by
  have hd : Differentiable ℝ (cutoff r) := (cutoff_smooth r).differentiable (by simp)
  have h1 : ContDiff ℝ (0+1 : WithTop ℕ∞) (cutoff r) := (cutoff_smooth r).of_le (by simp)
  have hc : Continuous (deriv (cutoff r)) := h1.deriv'.continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hd t).hasDerivAt)
    (hc.intervalIntegrable 0 r),cutoff_away hr (by linarith),cutoff_near hr (by linarith)]
  norm_num
#print axioms cutoff_deriv_support
#print axioms cutoff_signed_total
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
