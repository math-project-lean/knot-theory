import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeEndFullChart

/-! Radial energy and equality slots for the ORIGINAL native product-cone
tensor, with the actual knot speed and original normal plane. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeRadialTensor
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013
open BoundaryNativeEndFullChart

def fullNativeConeTensor (Y : Representative) (nu : ℝ) (p : fullEndSource)
    (u v : TangentSpace fullEndModel p) : ℝ :=
  u.2 * v.2 + tubeProductConeTensor Y nu p.1 u.1 v.1

theorem native_radial_sq_le (Y : Representative) (nu : ℝ) (p : fullEndSource)
    (u : TangentSpace fullEndModel p) :
    (NormalCone.radialForm p.1.2 u.1.2)^2 ≤ fullNativeConeTensor Y nu p u u := by
  rw [fullNativeConeTensor, tubeProductConeTensor_apply, NormalCone.metric]
  nlinarith [sq_nonneg u.2,
    sq_nonneg (tubeLongitudinalSpeed Y p.1.1 * tubeLongitudeForm p.1.1 u.1.1),
    sq_nonneg (NormalCone.coneAngularForm nu p.1.2 u.1.2)]

theorem native_radial_eq_iff (Y : Representative) (nu : ℝ) (p : fullEndSource)
    (u : TangentSpace fullEndModel p) :
    fullNativeConeTensor Y nu p u u = (NormalCone.radialForm p.1.2 u.1.2)^2 ↔
      u.2 = 0 ∧ u.1.1 = 0 ∧ NormalCone.coneAngularForm nu p.1.2 u.1.2 = 0 := by
  rw [fullNativeConeTensor, tubeProductConeTensor_apply, NormalCone.metric]
  constructor
  · intro h
    have ht : u.2 = 0 := by
      nlinarith [sq_nonneg u.2,
        sq_nonneg (tubeLongitudinalSpeed Y p.1.1 * tubeLongitudeForm p.1.1 u.1.1),
        sq_nonneg (NormalCone.coneAngularForm nu p.1.2 u.1.2)]
    have hl : tubeLongitudinalSpeed Y p.1.1 * tubeLongitudeForm p.1.1 u.1.1 = 0 := by
      nlinarith [sq_nonneg u.2,
        sq_nonneg (tubeLongitudinalSpeed Y p.1.1 * tubeLongitudeForm p.1.1 u.1.1),
        sq_nonneg (NormalCone.coneAngularForm nu p.1.2 u.1.2)]
    have ha : NormalCone.coneAngularForm nu p.1.2 u.1.2 = 0 := by
      nlinarith [sq_nonneg u.2,
        sq_nonneg (tubeLongitudinalSpeed Y p.1.1 * tubeLongitudeForm p.1.1 u.1.1),
        sq_nonneg (NormalCone.coneAngularForm nu p.1.2 u.1.2)]
    exact ⟨ht, (tubeLongitudeForm_eq_zero_iff _ _).mp
      ((mul_eq_zero.mp hl).resolve_left (tubeLongitudinalSpeed_pos Y p.1.1).ne'), ha⟩
  · rintro ⟨ht, hl, ha⟩
    simp [ht, hl, ha, pow_two]

theorem radialUnit_pos_smul {r : ℝ} (hr : 0 < r) (z : E2) :
    NormalCone.radialUnit (r • z) = NormalCone.radialUnit z := by
  simp [NormalCone.radialUnit, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    smul_smul, mul_inv_rev, ne_of_gt hr]

theorem normal_metric_radial_ray (nu : ℝ) {r : ℝ} (hr : 0 < r) (z : E2) :
    NormalCone.metric nu (r • z) z z = ‖z‖^2 := by
  by_cases hz : z = 0
  · simp [hz, NormalCone.metric]
  · have hrz : r • z ≠ 0 := smul_ne_zero (ne_of_gt hr) hz
    have he : z = ‖z‖ • NormalCone.radialUnit (r • z) := by
      rw [radialUnit_pos_smul hr, NormalCone.radialUnit, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
    calc
      NormalCone.metric nu (r • z) z z =
          NormalCone.metric nu (r • z) (‖z‖ • NormalCone.radialUnit (r • z))
            (‖z‖ • NormalCone.radialUnit (r • z)) := congrArg₂ (NormalCone.metric nu (r • z)) he he
      _ = ‖z‖^2 := by simp [NormalCone.metric, hrz, pow_two]

theorem fullNativeConeTensor_radial_ray (Y : Representative) (nu : ℝ)
    (c : Circle) (t : Completion.PositiveTime) {r : ℝ} (hr : 0 < r) (z : E2) :
    fullNativeConeTensor Y nu ((c, r • z), t) ((0, z), 0) ((0, z), 0) = ‖z‖^2 := by
  rw [fullNativeConeTensor, tubeProductConeTensor_apply]
  simp only [map_zero, mul_zero, zero_add]
  exact normal_metric_radial_ray nu hr z

#print axioms native_radial_sq_le
#print axioms native_radial_eq_iff
#print axioms fullNativeConeTensor_radial_ray

end KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeRadialTensor
