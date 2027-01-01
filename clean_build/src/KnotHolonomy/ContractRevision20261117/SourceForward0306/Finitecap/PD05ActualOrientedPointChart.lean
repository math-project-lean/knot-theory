import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05EuclideanOverlapCoordinates
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11CanonicalTypedStars
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open GC01
abbrev RawDoubleCoords := (Fin 3 → ℝ) × ℝ

/-- Choose the identity or the exact normal reflection used in the retained
seam atlas, using the retained signed calibration at the support point. -/
def actualPointOrientationCorrection (s : ℝ) : RawDoubleCoords →L[ℝ] RawDoubleCoords :=
  if 0 < s then ContinuousLinearMap.id ℝ _ else signedSeamReflection4

theorem actualPointOrientationCorrection_det_pos (s : ℝ) (signed : s^2 = 1) :
    0 < (actualPointOrientationCorrection s).det * s := by
  unfold actualPointOrientationCorrection
  split
  · rename_i h
    simpa [ContinuousLinearMap.det] using h
  · rename_i h
    have ne : s ≠ 0 := by intro e; rw [e] at signed; norm_num at signed
    have neg : s < 0 := lt_of_le_of_ne (le_of_not_gt h) ne
    change 0 < LinearMap.det signedSeamReflection4.toLinearMap * s
    rw [signedSeamReflection4_det,neg_one_mul]
    exact neg_pos.mpr neg

def actualPointOrientationCorrectionIso (s : ℝ) (signed : s^2 = 1) :
    RawDoubleCoords ≃L[ℝ] RawDoubleCoords :=
  (actualPointOrientationCorrection s).toContinuousLinearEquivOfDetNeZero
    (fun h => by
      have hp := actualPointOrientationCorrection_det_pos s signed
      rw [h,zero_mul] at hp
      exact (lt_irrefl _ hp))

def signedNativePointChart {X : Type} [TopologicalSpace X] (e : OpenPartialHomeomorph X RawDoubleCoords)
    (s : ℝ) (h : s^2 = 1) : OpenPartialHomeomorph X RawDoubleCoords :=
  convertChartModel (actualPointOrientationCorrectionIso s h) e

#print axioms actualPointOrientationCorrection_det_pos
#print axioms signedNativePointChart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
