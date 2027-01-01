import AxisIntegral036
import OffFubini036
import AxisLimit036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2660000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


open Real
set_option maxRecDepth 12300
variable {U : Set Plane} {R : Plane → Frame4} {Γ : TangentConn} {b h : Plane → ℝ}
  {K : Connection RGB}
local notation "C₀" => srcConn R Γ h K
local notation "C₁" => tgtConn R Γ h K
local notation "mass₀" => (((4 * Real.pi)^2)⁻¹ : ℝ)

theorem integrate_sheet {A : FirstMatrix} {B : ZeroMatrix}
    (r : GaussianAtlas U R b A B) (e : Plane → Plane) (N : ℕ) [NeZero N]
    (k : ZMod N) (hk : k ≠ 0) (H Z : ZeroMatrix) (L : Hue)
    (d : FrameFacts U R Γ h) (hK : ContDiffOn ℝ ∞ K U)
    (data : AxisInput r mass₀ e (turnBy N k) (C₀) (C₁) H Z)
    (hframe : ∀ x, axisBase x ∈ U → ∃ a, axisFrame (R (axisBase x)) a)
    (hpos : ∀ y ∈ U, 0 < LinearMap.det (R y).toLinearEquiv.toLinearMap)
    (hH : ∀ x, axisBase x ∈ U → ∀ a, axisFrame (R (axisBase x)) a →
      fibreMatrix (H (axisBase x)) = rot (cos (turnAngle N k)) (-sin (turnAngle N k)) ⊗ₖ L)
    (hZ : ∀ x, axisBase x ∈ U → ∀ a, axisFrame (R (axisBase x)) a →
      Z (axisBase x) = H (axisBase x)) :
    let f := sheetRow b R Γ K (-turnAngle N k) L
    Integrable f volume ∧ (∫ p, offLimit R b mass₀ (turnBy N k) (C₀) (C₁) H Z p) = ∫ x, f x := by
  let θ := -turnAngle N k
  let J := offLimit R b mass₀ (turnBy N k) (C₀) (C₁) H Z
  have hθ : sin (θ/2) ≠ 0 := by
    have ht := turn_small k hk
    unfold θ
    rw [neg_div,sin_neg]
    exact neg_ne_zero.mpr (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  have hm : planeMatrix (turnBy N k) = rot (cos θ) (-sin θ) := by
    simp only [θ,cos_neg,sin_neg,neg_neg,turn_matrix]
  have hr : (fun x => ∫ z, J (x,z)) = sheetRow b R Γ K θ L := by
    funext x
    by_cases hx : axisBase x ∈ U
    · obtain ⟨a,ha⟩ := hframe x hx
      have hl : fibreMatrix (H (axisBase x)) = rot (cos θ) (sin θ) ⊗ₖ L := by
        rw [hH x hx a ha]
        simp only [θ,cos_neg,sin_neg]
      exact d.integrate_off hK b x hx a ha (hpos _ hx) (turnBy N k) θ hθ hm H Z L
        (hZ x hx a ha) hl
    · have hb : b (axisBase x) = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (r.win.inU (r.win.inV h)))
      simp [J,offLimit,sheetRow,sheetWeight,hb]
  have hJ : Integrable J (volume.prod volume) := data.limit_integrable
  have hInt := hJ.integral_prod_left
  rw [hr] at hInt
  exact ⟨hInt, data.fubini.trans (congrArg (fun f : Axis2 → ℝ => ∫ x, f x) hr)⟩

#print axioms integrate_sheet
end Knot036.Chart
end
