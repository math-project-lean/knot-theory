import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03ScaledCutoff
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeWeakJetFaithfulness
open NativeEuclideanL2 NativeCompactMultipliers NativeMollifiers NativeMollifierApproximation

def mollifiedCutoffField (d r m : ℕ) (ε : ℝ) (hε : 0 < ε) (R : ℝ)
    (J : WeakJetData d r m) (x : NativeE d) : NativeE r :=
  scaledCoreCutoff d R x • smoothTest d r ε hε (J.slot (zeroJetIndex d m)) x

theorem mollifiedCutoffField_smooth (d r m : ℕ) (ε : ℝ) (hε : 0 < ε) (R : ℝ)
    (J : WeakJetData d r m) : ContDiff ℝ ∞ (mollifiedCutoffField d r m ε hε R J) :=
  (scaledCoreCutoff_contDiff d R).smul
    (smoothTest_contDiff d r ε hε _ ((Lp.memLp _).locallyIntegrable (by norm_num)))

theorem mollifiedCutoffField_compact (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (R : ℝ) (hR : 0 < R) (J : WeakJetData d r m) :
    HasCompactSupport (mollifiedCutoffField d r m ε hε R J) := by
  apply (scaledCoreCutoff_compact d R hR).mono
  intro x hx
  by_contra hz
  have he : scaledCoreCutoff d R x = 0 := not_not.mp hz
  exact hx (by simp only [mollifiedCutoffField,he,zero_smul])

/-- Concrete actual Schwartz approximants, built from the existing E06
mollifier of the SAME weak zeroth slot and the constructed scaled cutoff. -/
def mollifiedCutoffSchwartz (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (R : ℝ) (hR : 0 < R) (J : WeakJetData d r m) : SchwartzMap (NativeE d) (NativeE r) :=
  (mollifiedCutoffField_compact d r m ε hε R hR J).toSchwartzMap
    (mollifiedCutoffField_smooth d r m ε hε R J)

theorem mollifiedCutoffSchwartz_value (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (R : ℝ) (hR : 0 < R) (J : WeakJetData d r m) (x : NativeE d) :
    mollifiedCutoffSchwartz d r m ε hε R hR J x = mollifiedCutoffField d r m ε hε R J x := rfl

def mollifiedCutoffGraphCore (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (R : ℝ) (hR : 0 < R) (J : WeakJetData d r m) : SchwartzGraphCore d r m :=
  mollifiedCutoffSchwartz d r m ε hε R hR J

theorem mollifiedCutoffGraphCore_readout (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (R : ℝ) (hR : 0 < R) (J : WeakJetData d r m) :
    schwartzReadout d r m (mollifiedCutoffGraphCore d r m ε hε R hR J) =
      mollifiedCutoffSchwartz d r m ε hε R hR J := rfl

theorem mollifiedCutoff_plateau (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (R : ℝ) (hR : 0 < R) (J : WeakJetData d r m) (x : NativeE d) (hx : ‖x‖ ≤ R) :
    mollifiedCutoffSchwartz d r m ε hε R hR J x =
      smoothTest d r ε hε (J.slot (zeroJetIndex d m)) x := by
  rw [mollifiedCutoffSchwartz_value, mollifiedCutoffField, scaledCoreCutoff_one d R hR x hx, one_smul]

/-- Equality on a genuine neighborhood, ready for the literal all-slot
local derivative readback. No convergence or onto assertion is assumed. -/
theorem mollifiedCutoff_local_readback (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (R : ℝ) (hR : 0 < R) (J : WeakJetData d r m) (x : NativeE d) (hx : ‖x‖ < R) :
    (mollifiedCutoffSchwartz d r m ε hε R hR J : NativeE d → NativeE r) =ᶠ[𝓝 x]
      smoothTest d r ε hε (J.slot (zeroJetIndex d m)) := by
  have hxball : x ∈ Metric.ball (0 : NativeE d) R := by simpa only [Metric.mem_ball,dist_zero_right] using hx
  filter_upwards [Metric.isOpen_ball.mem_nhds hxball] with y hy
  have hy' : ‖y‖ < R := by simpa only [Metric.mem_ball,dist_zero_right] using hy
  exact mollifiedCutoff_plateau d r m ε hε R hR J y hy'.le

theorem mollifiedCutoff_completed_weak_core (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (R : ℝ) (hR : 0 < R) (J : WeakJetData d r m) :
    completedWeakJet d r m
      (mollifiedCutoffGraphCore d r m ε hε R hR J : SchwartzGraphCompletion d r m) =
      schwartzWeakJet d r m (mollifiedCutoffSchwartz d r m ε hε R hR J) := by
  rw [completedWeakJet_core]
  rfl

end NativeWeakJetFaithfulness
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.mollifiedCutoffSchwartz
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.mollifiedCutoff_local_readback
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.mollifiedCutoff_completed_weak_core
