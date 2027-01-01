import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06AEReadback
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeEuclideanL2
open NativeMollifiers NativeMollifierApproximation NativeCompactTestStages

/-- An output realization of actual finite weak-jet data by jointly chosen
smooth representatives. No convergence or original native identification is
an input field; the constructor below produces every field from J. -/
structure SmoothWeakJetRealization (d r m : ℕ) where
  jet : WeakJetData d r m
  representative : JetIndex d m → NativeE d → NativeE r
  smooth : ∀ a, ContDiff ℝ ∞ (representative a)
  ae_readback : ∀ a, (jet.slot a : NativeE d → NativeE r) =ᵐ[volume] representative a

def smoothWeakJetApproximation (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (J : WeakJetData d r m) : SmoothWeakJetRealization d r m where
  jet := mollifiedWeakJets d r m ε hε J
  representative a := smoothTest d r ε hε (J.slot a)
  smooth a := smoothTest_contDiff d r ε hε (J.slot a)
    ((Lp.memLp (J.slot a)).locallyIntegrable (by norm_num))
  ae_readback a := l2Mollify_ae_smoothTest d r ε hε (J.slot a)

/-- Literal restricted L2 norm, not an identification with a Sobolev or Riesz
carrier. This works for every set and hence for each requested nested compact. -/
def restrictedL2Norm (d r : ℕ) (K : Set (NativeE d)) (u : ChartL2 d r) : ℝ :=
  (eLpNorm (u : NativeE d → NativeE r) 2 (volume.restrict K)).toReal

theorem restrictedL2Norm_nonneg (d r : ℕ) (K : Set (NativeE d)) (u : ChartL2 d r) :
    0 ≤ restrictedL2Norm d r K u := ENNReal.toReal_nonneg

theorem restrictedL2Norm_le (d r : ℕ) (K : Set (NativeE d)) (u : ChartL2 d r) :
    restrictedL2Norm d r K u ≤ ‖u‖ := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (ne_of_lt (Lp.memLp u)) (eLpNorm_restrict_le _ 2 volume K)

theorem restrictedSlotError_tendsto (d r m : ℕ) (K : Set (NativeE d))
    (J : WeakJetData d r m) (margin : ℝ) (hm : 0 < margin) (a : JetIndex d m) :
    Tendsto (fun n => restrictedL2Norm d r K (slotApproximation d r m margin hm J a n - J.slot a))
      atTop (𝓝 0) := by
  have hc : Tendsto (fun _ : ℕ => J.slot a) atTop (𝓝 (J.slot a)) := tendsto_const_nhds
  have hh : Tendsto (fun n => ‖slotApproximation d r m margin hm J a n - J.slot a‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using ((slotApproximation_tendsto d r m margin hm J a).sub hc).norm
  exact squeeze_zero (fun n => restrictedL2Norm_nonneg d r K _)
    (fun n => restrictedL2Norm_le d r K _) hh

def restrictedFiniteJetError (d r m : ℕ) (K : Set (NativeE d))
    (J : WeakJetData d r m) (margin : ℝ) (hm : 0 < margin) (n : ℕ) : ℝ :=
  ∑ a : JetIndex d m,
    restrictedL2Norm d r K (slotApproximation d r m margin hm J a n - J.slot a) ^ 2

theorem restrictedFiniteJetError_tendsto (d r m : ℕ) (K : Set (NativeE d))
    (J : WeakJetData d r m) (margin : ℝ) (hm : 0 < margin) :
    Tendsto (restrictedFiniteJetError d r m K J margin hm) atTop (𝓝 0) := by
  have hh : ∀ a : JetIndex d m,
      Tendsto (fun n => restrictedL2Norm d r K
        (slotApproximation d r m margin hm J a n - J.slot a)^2) atTop (𝓝 0) := by
    intro a
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (restrictedSlotError_tendsto d r m K J margin hm a).pow 2
  change Tendsto (fun n => ∑ a : JetIndex d m,
    restrictedL2Norm d r K (slotApproximation d r m margin hm J a n - J.slot a)^2) atTop (𝓝 0)
  simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun a _ => hh a)

#print axioms smoothWeakJetApproximation
#print axioms restrictedL2Norm_le
#print axioms restrictedFiniteJetError_tendsto
end NativeEuclideanL2
end KnotHolonomy.ContractRevision20261117.SourceForward0306
