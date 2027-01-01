import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family KnotNormalTwoFrame KnotBoundaryTorus

/-- The oriented normal circle uses the SAME ordered real/imaginary basis
as the original positive meridian. No arbitrary S1 equivalence is selected. -/
def normalDirection (v : E2) (hv : v ≠ 0) : Circle :=
  ⟨Complex.orthonormalBasisOneI.repr.symm (‖v‖⁻¹ • v), by
    apply mem_sphere_zero_iff_norm.mpr
    change ‖Complex.orthonormalBasisOneI.repr.symm (‖v‖⁻¹ • v)‖ = 1
    rw [LinearIsometryEquiv.norm_map,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)⟩

theorem circleCoordinates_normalDirection (v : E2) (hv : v ≠ 0) :
    circleCoordinates (normalDirection v hv) = ‖v‖⁻¹ • v := by
  change Complex.orthonormalBasisOneI.repr
    (Complex.orthonormalBasisOneI.repr.symm (‖v‖⁻¹ • v)) = _
  exact Complex.orthonormalBasisOneI.repr.apply_symm_apply _

theorem normalDirection_continuous :
    Continuous (fun v : {v : E2 // v ≠ 0} => normalDirection v.val v.property) := by
  apply Continuous.subtype_mk
  exact Complex.orthonormalBasisOneI.repr.symm.continuous.comp
    ((continuous_subtype_val.norm.inv₀ (fun v => norm_ne_zero_iff.mpr v.property)).smul
      continuous_subtype_val)

theorem positive_circle_vector_ne_zero (r : ℝ) (hr : 0 < r) (z : Circle) :
    r • circleCoordinates z ≠ 0 := by
  apply smul_ne_zero (ne_of_gt hr)
  intro hz
  have hn := circleCoordinates_norm z
  rw [hz,norm_zero] at hn
  norm_num at hn

theorem normalDirection_positive_circle (r : ℝ) (hr : 0 < r) (z : Circle) :
    normalDirection (r • circleCoordinates z) (positive_circle_vector_ne_zero r hr z) = z := by
  apply circleCoordinates_injective
  rw [circleCoordinates_normalDirection,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
    circleCoordinates_norm,mul_one,smul_smul,inv_mul_cancel₀ (ne_of_gt hr),one_smul]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.normalDirection_continuous
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.normalDirection_positive_circle
