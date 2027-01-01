import KnotHolonomy.ContractRevision20261029.L2WeakPairingLimit
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact L2 control of a separated time test and spatial Hilbert test.
This passes the existing spacetime weak equation to the original spatial
L2 completion; it asserts no regularity of the solution. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ProductL2SeparatedTests
variable {X T V : Type*} [MeasurableSpace X] [MeasurableSpace T]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (mu : Measure X) (eta : Measure T) [SFinite mu] [SFinite eta]

theorem separatedL2_memLp {f : X → V} {h : T → ℝ}
    (hf : MemLp f 2 mu) (hh : MemLp h 2 eta) :
    MemLp (fun p : X × T => h p.2 • f p.1) 2 (mu.prod eta) := by
  apply (memLp_two_iff_integrable_sq_norm
    (hh.aestronglyMeasurable.comp_snd.smul hf.aestronglyMeasurable.comp_fst)).mpr
  change Integrable (fun p : X × T => ‖h p.2 • f p.1‖^2) (mu.prod eta)
  have hi := (hf.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).mul_prod
    (hh.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
  simpa only [Pi.smul_apply,norm_smul,mul_pow,mul_comm] using hi

theorem separatedL2_eLpNorm {f : X → V} {h : T → ℝ}
    (hf : MemLp f 2 mu) (hh : MemLp h 2 eta) :
    eLpNorm (fun p : X × T => h p.2 • f p.1) 2 (mu.prod eta) =
      eLpNorm f 2 mu * eLpNorm h 2 eta := by
  have hs := separatedL2_memLp mu eta hf hh
  have hi : (∫ p : X × T, ‖h p.2 • f p.1‖^2 ∂mu.prod eta) =
      (∫ x, ‖f x‖^2 ∂mu) * ∫ t, ‖h t‖^2 ∂eta := by
    simpa only [norm_smul,mul_pow,mul_comm] using
      (integral_prod_mul (μ := mu) (ν := eta) (fun x => ‖f x‖^2) (fun t => ‖h t‖^2))
  rw [hs.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    hh.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [hi,Real.mul_rpow (integral_nonneg (fun _ => sq_nonneg _))
    (integral_nonneg (fun _ => sq_nonneg _)),ENNReal.ofReal_mul
      (Real.rpow_nonneg (integral_nonneg (fun _ => sq_nonneg _)) _)]

theorem separatedL2_tendsto {f : ℕ → X → V} {F : X → V} {h : T → ℝ}
    (hf : ∀ n, MemLp (f n) 2 mu) (hF : MemLp F 2 mu) (hh : MemLp h 2 eta)
    (hc : Tendsto (fun n => eLpNorm (f n-F) 2 mu) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      ((fun p : X × T => h p.2 • f n p.1)-(fun p => h p.2 • F p.1))
      2 (mu.prod eta)) atTop (𝓝 0) := by
  have he (n : ℕ) :
      ((fun p : X × T => h p.2 • f n p.1)-(fun p => h p.2 • F p.1)) =
        fun p => h p.2 • (f n-F) p.1 := by
    funext p
    simp only [Pi.sub_apply,smul_sub]
  simp only [he,separatedL2_eLpNorm mu eta ((hf _).sub hF) hh]
  simpa only [zero_mul,Function.comp_def] using
    (ENNReal.continuous_mul_const hh.eLpNorm_ne_top).continuousAt.tendsto.comp hc

#print axioms separatedL2_memLp
#print axioms separatedL2_eLpNorm
#print axioms separatedL2_tendsto
end KnotHolonomy.ContractRevision20261029.ProductL2SeparatedTests
end
