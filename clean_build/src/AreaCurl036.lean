import SheetStokes036
import SheetOneForm036
import SheetAbelian036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


open Real
abbrev axialBasis (k : Fin 2) : Axis2 := EuclideanSpace.basisFun (Fin 2) ℝ k

def axialWeight (b : Plane → ℝ) (u : Axis2) : ℝ := b (axisBase u)^2

def planarCurl (f g : Axis2 → ℝ) (u : Axis2) : ℝ :=
  fderiv ℝ g u (axialBasis 0) - fderiv ℝ f u (axialBasis 1)

def movingBoundary (b f g : Axis2 → ℝ) (u : Axis2) : ℝ :=
  fderiv ℝ b u (axialBasis 1) * f u - fderiv ℝ b u (axialBasis 0) * g u

def axialSlot (B : Connection Plane) (i j : Fin 4) (k : Fin 4) :=
  sheetSlot B i j (unit k)

def boundaryRow (b : Plane → ℝ) (B : Connection Plane) (i j : Fin 4) (u : Axis2) : ℝ :=
  movingBoundary (axialWeight b) (axialSlot B i j 0) (axialSlot B i j 1) u / (-2 * π)

theorem axial_curl_value {U : Set Plane} {B : Connection Plane} (hU : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U) (i j : Fin 4) (x : Axis2) (hx : axisBase x ∈ U)
    (hc : B (axisBase x) (unit 0) * B (axisBase x) (unit 1) =
        B (axisBase x) (unit 1) * B (axisBase x) (unit 0)) :
    planeMatrix (connectionField B (axisBase x) (unit 0) (unit 1)) i j =
      planarCurl (axialSlot B i j 0) (axialSlot B i j 1) x := by
  have h₀ : axisBase (axialBasis 0) = unit 0 :=
    (inclAxis_apply _).symm.trans (inclAxis_unit 0)
  have h₁ : axisBase (axialBasis 1) = unit 1 :=
    (inclAxis_apply _).symm.trans (inclAxis_unit 1)
  unfold planarCurl axialSlot connectionField
  rw [sheetSlot_derivative hU hB _ _ _ _ hx,sheetSlot_derivative hU hB _ _ _ _ hx,
    h₀,h₁,hc,sub_self,add_zero,planeMatrix_sub]
  rfl

theorem axial_boundary_integral {U : Set Plane} {B : Connection Plane}
    {b : Plane → ℝ} (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (hK : tsupport b ⊆ U)
    (i j : Fin 4) :
    (∫ x, axialWeight b x * planarCurl (axialSlot B i j 0) (axialSlot B i j 1) x / (-2 * π)) =
      ∫ x, boundaryRow b B i j x := by
  obtain ⟨ht,hu,hv⟩ := sheet_weight_good hb hk hK
  unfold boundaryRow
  rw [integral_div,integral_div]
  exact congrArg (· / (-2 * π)) (sheet_stokes (hU.preimage axisBase_continuous) ht hu hv
    (sheetSlot_smooth hB i j (unit 0)) (sheetSlot_smooth hB i j (unit 1))
    (axialBasis 0) (axialBasis 1))

theorem field_on_basis {U : Set Plane} {B : Connection Plane} (hU : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U) (i j : Fin 4) (x : Axis2) (hx : axisBase x ∈ U)
    (R : Frame4) (a : ℝ) (ha : axisFrame R a)
    (hc : B (axisBase x) (unit 0) * B (axisBase x) (unit 1) =
        B (axisBase x) (unit 1) * B (axisBase x) (unit 0)) :
    spinRiemann B R (axisBase x) 0 1 i j =
      axisDet R * planarCurl (axialSlot B i j 0) (axialSlot B i j 1) x := by
  unfold spinRiemann
  rw [frame_field_area B R a ha,planeMatrix_smul,Matrix.smul_apply,smul_eq_mul,
    axial_curl_value hU hB _ _ _ hx hc]
#print axioms axialBasis
#print axioms axialWeight
#print axioms planarCurl
#print axioms movingBoundary
#print axioms axialSlot
#print axioms boundaryRow
#print axioms axial_curl_value
#print axioms axial_boundary_integral
#print axioms field_on_basis
end Knot036.Chart
end
