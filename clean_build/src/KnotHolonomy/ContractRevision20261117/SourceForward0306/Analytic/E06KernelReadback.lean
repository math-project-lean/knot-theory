import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06Testing
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeEuclideanL2
open NativeMollifiers NativeMollifierApproximation NativeCompactTestStages

theorem smoothKernel_readback (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (u : ChartL2 d r) (x : NativeE d) (v : NativeE r) :
    weakTestPair d r u (translatedKernel d r ε hε x v) =
      inner ℝ v (smoothTest d r ε hε u x) := by
  have hi := (mollifier_compact d ε hε).convolutionExists_left (μ := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ) (mollifier_smooth d ε hε).continuous
    ((Lp.memLp u).locallyIntegrable (by norm_num)) x
  have hi' : Integrable (fun y : NativeE d => mollifier d ε hε y • u (x-y)) volume := hi
  change (∫ y : NativeE d, inner ℝ (u y) (mollifier d ε hε (x-y) • v)) =
    inner ℝ v (∫ y : NativeE d, mollifier d ε hε y • u (x-y))
  rw [← integral_inner (𝕜 := ℝ) hi' v]
  have hs := integral_sub_left_eq_self
    (fun y : NativeE d => inner ℝ v (mollifier d ε hε y • u (x-y))) volume x
  rw [← hs]
  apply integral_congr_ae
  filter_upwards [] with y
  have hy : x-(x-y)=y := by abel
  rw [hy,inner_smul_right,inner_smul_right,real_inner_comm (u y) v]

theorem mollify_l2Distribution_readback (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (u : ChartL2 d r) (x : NativeE d) (v : NativeE r) :
    mollifyDistribution d r ε hε (l2Distribution d r u) x v =
      inner ℝ v (smoothTest d r ε hε u x) := by
  unfold mollifyDistribution
  rw [l2Distribution_readback]
  exact smoothKernel_readback d r ε hε u x v

#print axioms smoothKernel_readback
#print axioms mollify_l2Distribution_readback
end NativeEuclideanL2
end KnotHolonomy.ContractRevision20261117.SourceForward0306
