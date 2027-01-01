import KnotHolonomy.ContractRevision20261020.NativeLocalL2LimitMembership
import KnotHolonomy.ContractRevision20261020.NativeSmoothWeakTests

/-! An actual scalar partial derivative passes to the SAME two local L2
limits. The approximants are smooth only on the genuine open set, and all
tests have compact support there. This applies unchanged when the open
set is a full normal cover and its compact test support crosses the axis. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

variable {n : ℕ}

/-- The weak derivative is the limit of the literal derivatives of the
same smooth approximants; no derivative witness is chosen separately. -/
theorem nativeLocalWeak_partial_of_smooth_limits
    (U : Set (Model n)) (hU : IsOpen U)
    (fN : ℕ → Model n → ℝ) (f df : Model n → ℝ) (v : Model n)
    (hfN : ∀ N, ContDiffOn ℝ ∞ (fN N) U)
    (hconvF : ∀ C : Set (Model n), IsCompact C → C ⊆ U →
      Tendsto (fun N => eLpNorm (fN N-f) 2 (volume.restrict C)) atTop (𝓝 0))
    (hconvDF : ∀ C : Set (Model n), IsCompact C → C ⊆ U →
      Tendsto (fun N => eLpNorm ((fun z => fderiv ℝ (fN N) z v)-df) 2
        (volume.restrict C)) atTop (𝓝 0)) :
    ∀ (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U →
      (∫ z, df z*test z) = -(∫ z, f z*fderiv ℝ test z v) := by
  have hfN2 (N : ℕ) : LocallyL2 U (fN N) := by
    intro C hC hCU
    exact nativeContinuousOn_compact_memLp C hC _ ((hfN N).continuousOn.mono hCU)
  have hdfN2 (N : ℕ) : LocallyL2 U (fun z => fderiv ℝ (fN N) z v) := by
    intro C hC hCU
    exact nativeContinuousOn_compact_memLp C hC _
      (((hfN N).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
        continuousOn_const |>.mono hCU)
  have hf := nativeLocallyL2_of_eLpNorm_sub_tendsto U fN f hfN2 hconvF
  have hdf := nativeLocallyL2_of_eLpNorm_sub_tendsto U
    (fun N z => fderiv ℝ (fN N) z v) df hdfN2 hconvDF
  intro test htest hcompact hsub
  have hzero : ∀ z, z ∉ tsupport test → test z = 0 :=
    fun _ hz => image_eq_zero_of_notMem_tsupport hz
  have hDtest : Continuous (fun z => fderiv ℝ test z v) :=
    (htest.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDzero : ∀ z, z ∉ tsupport test → fderiv ℝ test z v = 0 := by
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ hz]
    rfl
  have hleft := nativeLocalL2_testPairing_tendsto U
    (fun N z => fderiv ℝ (fN N) z v) df hdfN2 hdf hconvDF
    (tsupport test) hcompact hsub test htest.continuous.continuousOn hzero
  have hright := nativeLocalL2_testPairing_tendsto U fN f hfN2 hf hconvF
    (tsupport test) hcompact hsub (fun z => fderiv ℝ test z v) hDtest.continuousOn hDzero
  have hidentity (N : ℕ) :
      (∫ z, fderiv ℝ (fN N) z v*test z) =
        -(∫ z, fN N z*fderiv ℝ test z v) :=
    nativeLocalSmooth_partial_test_identity U hU (fN N) (hfN N) v
      test htest hcompact hsub
  exact tendsto_nhds_unique hleft
    (hright.neg.congr' (Eventually.of_forall (fun N => (hidentity N).symm)))

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
