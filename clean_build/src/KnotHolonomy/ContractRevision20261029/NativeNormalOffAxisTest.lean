import KnotHolonomy.ContractRevision20261020.NativeNormalCoverSections
import KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness

/-! An ORIGINAL uncovered normal test supported away from the axis pulls
back to a genuine smooth compactly supported test on the whole normal
cover. The radius-preserving covering map is only smooth off the axis;
at the axis the pulled-back test is proved to be locally zero. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261029.NativeNormalOffAxisTest
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverSections
open KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness

theorem normalTestPullback_tsupport_subset (nu : ℕ) (test : Model 4 → ℝ) :
    tsupport (test ∘ normalUniformizingCoordinates nu) ⊆
      normalUniformizingCoordinates nu ⁻¹' tsupport test := by
  apply closure_minimal
  · intro z hz
    exact subset_closure hz
  · exact (isClosed_tsupport test).preimage (normalUniformizingCoordinates_continuous nu)

theorem normalTestPullback_hasCompactSupport (nu : ℕ) (test : Model 4 → ℝ)
    (hsupp : HasCompactSupport test) :
    HasCompactSupport (test ∘ normalUniformizingCoordinates nu) :=
  (actualNormalUniformizingCoordinates_preimage_isCompact nu (tsupport test) hsupp).of_isClosed_subset
    (isClosed_tsupport _) (normalTestPullback_tsupport_subset nu test)

theorem normalOffAxisTestPullback_contDiff (nu : ℕ) (test : Model 4 → ℝ)
    (htest : ContDiff ℝ ∞ test)
    (hoff : tsupport test ⊆ {z | normalProjection z ≠ 0}) :
    ContDiff ℝ ∞ (test ∘ normalUniformizingCoordinates nu) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : normalProjection z = 0
  · have hn : normalUniformizingCoordinates nu z ∉ tsupport test := by
      rw [normalUniformizingCoordinates_eq_self_of_axis nu z hz]
      exact fun h => hoff h hz
    have he : test =ᶠ[𝓝 (normalUniformizingCoordinates nu z)] fun _ => 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hn
    exact contDiffAt_const.congr_of_eventuallyEq
      (he.comp_tendsto (normalUniformizingCoordinates_continuous nu).continuousAt)
  · exact htest.contDiffAt.comp z (normalUniformizingCoordinates_contDiffAt nu hz)

theorem normalTestPullback_fderiv (nu : ℕ) (test : Model 4 → ℝ)
    (htest : ContDiff ℝ ∞ test) (z : Model 4) (hz : normalProjection z ≠ 0) :
    fderiv ℝ (test ∘ normalUniformizingCoordinates nu) z =
      (fderiv ℝ test (normalUniformizingCoordinates nu z)).comp
        (fderiv ℝ (normalUniformizingCoordinates nu) z) :=
  fderiv_comp z (htest.differentiable (by simp) _)
    ((normalUniformizingCoordinates_contDiffAt nu hz).differentiableAt (by simp))

#print axioms normalOffAxisTestPullback_contDiff
#print axioms normalTestPullback_hasCompactSupport
#print axioms normalTestPullback_fderiv
end KnotHolonomy.ContractRevision20261029.NativeNormalOffAxisTest
