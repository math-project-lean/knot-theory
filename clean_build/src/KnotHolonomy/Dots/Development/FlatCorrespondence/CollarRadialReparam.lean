import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarLogPolar
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! An orientation-preserving change from an unrestricted real coordinate to
the actual logarithmic radial interval. It makes the inner-tube covering a
genuinely global smooth map without totalizing the tube parametrization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Filter Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- A smooth radial coordinate with image precisely below log R. -/
def collarRadialCoordinate (R t : ℝ) : ℝ := Real.log R - Real.exp (-t)

theorem collarRadialCoordinate_lt (R t : ℝ) : collarRadialCoordinate R t < Real.log R := by
  dsimp [collarRadialCoordinate]
  linarith [Real.exp_pos (-t)]

theorem collarRadialCoordinate_contDiff (R : ℝ) :
    ContDiff ℝ ∞ (collarRadialCoordinate R) :=
  contDiff_const.sub (Real.contDiff_exp.comp contDiff_id.neg)

theorem collarRadialCoordinate_hasDerivAt (R t : ℝ) :
    HasDerivAt (collarRadialCoordinate R) (Real.exp (-t)) t := by
  convert! (hasDerivAt_const t (Real.log R)).sub
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg) using 1
  simp

/-- The radial change preserves the normal radial orientation. -/
theorem collarRadialCoordinate_deriv_pos (R t : ℝ) :
    0 < deriv (collarRadialCoordinate R) t := by
  rw [(collarRadialCoordinate_hasDerivAt R t).deriv]
  exact Real.exp_pos _

/-- Explicit inverse on the true logarithmic radial interval. -/
def collarRadialInverse (R r : ℝ) : ℝ := -Real.log (Real.log R - r)

@[simp] theorem collarRadialInverse_coordinate (R t : ℝ) :
    collarRadialInverse R (collarRadialCoordinate R t) = t := by
  simp [collarRadialInverse, collarRadialCoordinate]

theorem collarRadialCoordinate_inverse {R r : ℝ} (hr : r < Real.log R) :
    collarRadialCoordinate R (collarRadialInverse R r) = r := by
  dsimp [collarRadialCoordinate, collarRadialInverse]
  rw [neg_neg, Real.exp_log (sub_pos.mpr hr)]
  ring

theorem collarRadialInverse_contDiffAt {R r : ℝ} (hr : r < Real.log R) :
    ContDiffAt ℝ ∞ (collarRadialInverse R) r :=
  ((Real.contDiffAt_log.mpr (ne_of_gt (sub_pos.mpr hr))).comp r
    (contDiffAt_const.sub contDiffAt_id)).neg

/-- The longitude and positive normal angle are left literally unchanged. -/
def collarRadialReparam (R : ℝ) (w : CollarLogCoordinates) : CollarLogCoordinates :=
  (w.1, (collarRadialCoordinate R w.2.1, w.2.2))

theorem collarRadialReparam_contDiff (R : ℝ) :
    ContDiff ℝ ∞ (collarRadialReparam R) :=
  contDiff_fst.prodMk (((collarRadialCoordinate_contDiff R).comp
    (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd))

theorem collarRadialReparam_mem (R : ℝ) (w : CollarLogCoordinates) :
    collarRadialReparam R w ∈ collarLogDomain R :=
  ⟨mem_univ _, collarRadialCoordinate_lt R _, mem_univ _⟩

/-- A globally smooth covering parametrization of the genuine inner source. -/
def collarInnerPolar (R : ℝ) (w : CollarLogCoordinates) : Source :=
  collarLogPolar (collarRadialReparam R w)

theorem collarInnerPolar_contMDiff (R : ℝ) :
    ContMDiff 𝓘(ℝ, CollarLogCoordinates) sourceModel ∞ (collarInnerPolar R) :=
  collarLogPolar_contMDiff.comp (collarRadialReparam_contDiff R).contMDiff

theorem collarInnerPolar_mem {R : ℝ} (hR : 0 < R) (w : CollarLogCoordinates) :
    (collarInnerPolar R w).2 ≠ 0 ∧ ‖(collarInnerPolar R w).2‖ < R :=
  collarLogPolar_mem_inner hR (collarRadialReparam_mem R w)

theorem collarInnerPolar_longitude_period (R : ℝ) (w : CollarLogCoordinates) :
    collarInnerPolar R (w + (2 * Real.pi, (0, 0))) = collarInnerPolar R w := by
  simpa [collarInnerPolar, collarRadialReparam] using
    collarLogPolar_longitude_period (collarRadialReparam R w)

theorem collarInnerPolar_meridian_period (R : ℝ) (w : CollarLogCoordinates) :
    collarInnerPolar R (w + (0, (0, 2 * Real.pi))) = collarInnerPolar R w := by
  simpa [collarInnerPolar, collarRadialReparam] using
    collarLogPolar_meridian_period (collarRadialReparam R w)

end KnotHolonomy.Dots.Development.FlatCorrespondence
