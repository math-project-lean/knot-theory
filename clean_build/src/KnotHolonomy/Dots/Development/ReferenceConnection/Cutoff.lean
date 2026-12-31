import KnotHolonomy.Family.KnotExterior
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A genuine smooth radial cutoff inside the proved actual tube. The cutoff is
an actual one-dimensional smooth bump applied to squared normal radius, so it is
radial and smooth even at zero. Its support is controlled in the ambient sphere;
no compact-support assertion on the punctured complement is made. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Function Filter Set Topology

namespace KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotExterior

/-- A strictly inner radius at which the reference form is already in normal form. -/
def innerRadius (K : Representative) : ℝ := tubeRadius K / 4

/-- A larger radius still strictly inside the proved actual tube. -/
def outerRadius (K : Representative) : ℝ := tubeRadius K / 2

theorem innerRadius_pos (K : Representative) : 0 < innerRadius K := by
  exact div_pos (tubeRadius_pos K) (by norm_num)

theorem outerRadius_pos (K : Representative) : 0 < outerRadius K := by
  exact div_pos (tubeRadius_pos K) (by norm_num)

theorem innerRadius_lt_outerRadius (K : Representative) : innerRadius K < outerRadius K := by
  dsimp [innerRadius, outerRadius]
  linarith [tubeRadius_pos K]

theorem outerRadius_lt_tubeRadius (K : Representative) : outerRadius K < tubeRadius K :=
  half_lt_self (tubeRadius_pos K)

/-- The cutoff profile is a constructed smooth bump, not an assumed smooth function. -/
def radialProfile (K : Representative) : ContDiffBump (0 : ℝ) :=
  ⟨(innerRadius K)^2, (outerRadius K)^2, sq_pos_of_pos (innerRadius_pos K),
    by nlinarith [innerRadius_pos K, outerRadius_pos K, innerRadius_lt_outerRadius K]⟩

/-- An actual radial smooth cutoff on the original normal coordinate plane. -/
def radialCutoff (K : Representative) (v : E2) : ℝ := radialProfile K (‖v‖^2)

theorem radialCutoff_contDiff (K : Representative) : ContDiff ℝ ∞ (radialCutoff K) :=
  (radialProfile K).contDiff.comp (contDiff_norm_sq ℝ)

theorem radialCutoff_nonneg (K : Representative) (v : E2) : 0 ≤ radialCutoff K v :=
  (radialProfile K).nonneg

theorem radialCutoff_le_one (K : Representative) (v : E2) : radialCutoff K v ≤ 1 :=
  (radialProfile K).le_one

/-- Exact normal form throughout the actual closed inner-radius region. -/
theorem radialCutoff_eq_one (K : Representative) {v : E2} (hv : ‖v‖ ≤ innerRadius K) :
    radialCutoff K v = 1 := by
  apply (radialProfile K).one_of_mem_closedBall
  simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  rw [abs_of_nonneg (sq_nonneg ‖v‖)]
  change ‖v‖^2 ≤ (innerRadius K)^2
  nlinarith [norm_nonneg v, innerRadius_pos K]

/-- Exact vanishing from the outer radius onward, leaving a genuine collar before the tube edge. -/
theorem radialCutoff_eq_zero (K : Representative) {v : E2} (hv : outerRadius K ≤ ‖v‖) :
    radialCutoff K v = 0 := by
  apply (radialProfile K).zero_of_le_dist
  simp only [Real.dist_eq, sub_zero]
  rw [abs_of_nonneg (sq_nonneg ‖v‖)]
  change (outerRadius K)^2 ≤ ‖v‖^2
  nlinarith [norm_nonneg v, outerRadius_pos K]

/-- The cutoff depends only on the actual normal norm. -/
theorem radialCutoff_eq_of_norm_eq (K : Representative) {v w : E2} (h : ‖v‖ = ‖w‖) :
    radialCutoff K v = radialCutoff K w := by rw [radialCutoff, radialCutoff, h]

/-- The closed smaller tube, a compact subset of the ambient actual sphere. -/
def cutoffTube (K : Representative) : Set S3 :=
  tubeMap K '' closedRadialDomain (outerRadius K)

theorem cutoffTube_isCompact (K : Representative) : IsCompact (cutoffTube K) :=
  (closedRadialDomain_isCompact (outerRadius K)).image (tubeMap_contMDiff K).continuous

theorem cutoffTube_isClosed (K : Representative) : IsClosed (cutoffTube K) :=
  (cutoffTube_isCompact K).isClosed

/-- The closed cutoff region lies strictly inside the actual open tube. -/
theorem cutoffTube_subset_tubeImage (K : Representative) :
    cutoffTube K ⊆ (tubeImageOpen K : Set S3) := by
  rintro p ⟨q, hq, rfl⟩
  refine ⟨q, ?_, rfl⟩
  exact lt_of_le_of_lt hq (outerRadius_lt_tubeRadius K)

end KnotHolonomy.Dots.Development.ReferenceConnection
