import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E05

/-! Distribution component of fixed E05. The test kernel is constructed from
our normalized mollifier, and belongs to the actual E01 compact-test space. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology BigOperators
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeMollifiers
open NativeCompactTestStages

def translatedKernel (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (x : NativeE d) (v : NativeE r) : compactTests d r := by
  refine ⟨(fun y => mollifier d ε hε (x - y) • v), ?_,
    Metric.closedBall x ε, isCompact_closedBall x ε, ?_⟩
  · exact ((mollifier_smooth d ε hε).comp (contDiff_const.sub contDiff_id)).smul contDiff_const
  · intro y hy
    have hdist : ε < dist y x := lt_of_not_ge hy
    have hn : ε ≤ ‖x - y‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact le_of_lt hdist
    change mollifier d ε hε (x - y) • v = 0
    rw [mollifier_zero_of_radius d ε hε (x - y) hn, zero_smul]

/-- Actual physical chart distribution sampled against a translated test kernel. -/
def mollifyDistribution (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (T : ChartDistribution d r) (x : NativeE d) (v : NativeE r) : ℝ :=
  T.toLinearMap (translatedKernel d r ε hε x v)

theorem translatedKernel_add (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (x : NativeE d) (v w : NativeE r) :
    translatedKernel d r ε hε x (v + w) =
      translatedKernel d r ε hε x v + translatedKernel d r ε hε x w := by
  apply Subtype.ext
  funext y
  exact smul_add _ _ _

theorem mollifyDistribution_add (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (T : ChartDistribution d r) (x : NativeE d) (v w : NativeE r) :
    mollifyDistribution d r ε hε T x (v + w) =
      mollifyDistribution d r ε hε T x v + mollifyDistribution d r ε hε T x w := by
  unfold mollifyDistribution
  rw [translatedKernel_add, map_add]

#print axioms translatedKernel
#print axioms mollifyDistribution_add
end NativeMollifiers
end KnotHolonomy.ContractRevision20261117.SourceForward0306
