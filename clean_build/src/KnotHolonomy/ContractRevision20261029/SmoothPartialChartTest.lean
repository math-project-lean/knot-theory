import KnotHolonomy.ContractRevision20261020.NativeScalarChartDifferential
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! The literal zero extension of a compactly supported smooth scalar
through a genuine original partial chart. This constructs the Euclidean
tests used for physical Stokes; chart support and smoothness are derived. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261029.SmoothPartialChartTest
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

def partialChartTest (e : OpenPartialHomeomorph (Model n) M) (f : M → ℝ)
    (z : Model n) : ℝ := by
  classical
  exact if z ∈ e.source then f (e z) else 0

theorem partialChartTest_eq (e : OpenPartialHomeomorph (Model n) M) (f : M → ℝ)
    (z : Model n) (hz : z ∈ e.source) : partialChartTest e f z = f (e z) := by
  simp only [partialChartTest, if_pos hz]

theorem partialChartTest_tsupport_subset (e : OpenPartialHomeomorph (Model n) M)
    (f : M → ℝ) (hc : HasCompactSupport f) (hs : tsupport f ⊆ e.target) :
    tsupport (partialChartTest e f) ⊆ e.symm '' tsupport f := by
  classical
  apply closure_minimal
  · intro z hz
    by_cases hze : z ∈ e.source
    · refine ⟨e z, subset_tsupport f ?_, e.left_inv hze⟩
      simpa only [Function.mem_support, partialChartTest, if_pos hze] using hz
    · exact False.elim (hz (by simp only [partialChartTest, if_neg hze]))
  · exact (hc.image_of_continuousOn (e.continuousOn_invFun.mono hs)).isClosed

theorem partialChartTest_hasCompactSupport (e : OpenPartialHomeomorph (Model n) M)
    (f : M → ℝ) (hc : HasCompactSupport f) (hs : tsupport f ⊆ e.target) :
    HasCompactSupport (partialChartTest e f) :=
  (hc.image_of_continuousOn (e.continuousOn_invFun.mono hs)).of_isClosed_subset
    (isClosed_tsupport _) (partialChartTest_tsupport_subset e f hc hs)

theorem partialChartTest_tsupport_source (e : OpenPartialHomeomorph (Model n) M)
    (f : M → ℝ) (hc : HasCompactSupport f) (hs : tsupport f ⊆ e.target) :
    tsupport (partialChartTest e f) ⊆ e.source := by
  intro z hz
  obtain ⟨q,hq,rfl⟩ := partialChartTest_tsupport_subset e f hc hs hz
  exact e.map_target (hs hq)

theorem partialChartTest_contDiff (e : OpenPartialHomeomorph (Model n) M)
    (he : ContMDiffOn 𝓘(ℝ,Model n) (𝓡 n) ∞ e e.source)
    (f : M → ℝ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ e.target) :
    ContDiff ℝ ∞ (partialChartTest e f) := by
  apply contMDiff_iff_contDiff.mp
  apply contMDiff_of_tsupport
  intro z hz
  have hze := partialChartTest_tsupport_source e f hc hs hz
  apply (hf.contMDiffAt.comp z (he.contMDiffAt (e.open_source.mem_nhds hze))).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hze] with y hy
  simp only [partialChartTest, if_pos hy, Function.comp_apply]

theorem partialChartTest_fderiv (e : OpenPartialHomeomorph (Model n) M)
    (f : M → ℝ) (z : Model n) (hz : z ∈ e.source) :
    fderiv ℝ (partialChartTest e f) z = fderiv ℝ (fun y => f (e y)) z := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [e.open_source.mem_nhds hz] with y hy
  exact partialChartTest_eq e f y hy

/-- Multiplying a smooth compact test by a scalar smooth on a neighborhood
of its support produces a globally smooth compact test. -/
theorem smooth_mul_test_of_contDiffOn
    {U : Set (Model n)} (hU : IsOpen U) (a test : Model n → ℝ)
    (ha : ContDiffOn ℝ ∞ a U) (htest : ContDiff ℝ ∞ test)
    (hsub : tsupport test ⊆ U) : ContDiff ℝ ∞ (fun z => a z * test z) := by
  apply contMDiff_iff_contDiff.mp
  apply contMDiff_of_tsupport
  intro z hz
  have ht : z ∈ tsupport test := tsupport_mul_subset_right hz
  exact ((ha.contDiffAt (hU.mem_nhds (hsub ht))).mul htest.contDiffAt).contMDiffAt

#print axioms partialChartTest_contDiff
#print axioms partialChartTest_hasCompactSupport
#print axioms smooth_mul_test_of_contDiffOn
end KnotHolonomy.ContractRevision20261029.SmoothPartialChartTest
end
