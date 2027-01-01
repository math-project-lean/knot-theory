import P040ReuseRotation734Suspension
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Equator736
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.ContractRevision20261109.SourceSphereMembraneCycle001
open KnotHolonomy.ContractRevision20261109.SourceLoopCircle001
open Rotation734
/-- The actual common boundary of the rotated north and south membrane is
exactly the original manuscript equator, with the original positive Circle parameter. -/
theorem rotated_membrane_equator (t : unitInterval) :
    (cyclicSphere (sphereEquatorLoop t)).val =
      (northEquatorCircleHomeomorphZ (positiveCircleParam t)).val.val := by
  change (cyclicSphere (TauCeti.suspensionToSphere (northHalfTime 1,positiveCircleParam t))).val = _
  rw [rotated_original_suspension]
  ext i
  rw [northEquatorCircleHomeomorphZ_coordinates]
  fin_cases i <;> simp [northHalfTime, ←div_eq_mul_inv]

theorem rotated_north_boundary (t : unitInterval) :
    (cyclicSphere (sphereNorthSquare (1,t))).val =
      (northEquatorCircleHomeomorphZ (positiveCircleParam t)).val.val := by
  rw [sphereNorthSquare_one,rotated_membrane_equator]

theorem rotated_south_boundary (t : unitInterval) :
    (cyclicSphere (sphereSouthSquare (1,t))).val =
      (northEquatorCircleHomeomorphZ (positiveCircleParam t)).val.val := by
  rw [sphereSouthSquare_one,rotated_membrane_equator]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Equator736
