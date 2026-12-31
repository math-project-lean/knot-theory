import Pro002Resume.SignCoordinateVolume
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open Set Function MeasureTheory
open Pro002Resume.SignCoordinateVolume
open scoped ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 200000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure

abbrev AffineSpace4 := EuclideanSpace ℝ (Fin 4)

/-- The actual ordinary coordinate and its exact affine inverse. -/
def actualAffineCoordinateEquiv (b : AffineSpace4)
    (L : AffineSpace4 ≃L[ℝ] AffineSpace4) : AffineSpace4 ≃ₜ AffineSpace4 where
  toFun x := b + L x
  invFun z := L.symm (z - b)
  left_inv x := by simp only [add_sub_cancel_left,ContinuousLinearEquiv.symm_apply_apply]
  right_inv z := by
    change b + L (L.symm (z - b)) = z
    rw [ContinuousLinearEquiv.apply_symm_apply]
    abel
  continuous_toFun := continuous_const.add L.continuous
  continuous_invFun := L.symm.continuous.comp (continuous_id.sub continuous_const)

theorem actualAffineCoordinateEquiv_apply (b : AffineSpace4)
    (L : AffineSpace4 ≃L[ℝ] AffineSpace4) (x : AffineSpace4) :
    actualAffineCoordinateEquiv b L x = b + L x := rfl

/-- Every actual affine normalization has the original absolute determinant
Jacobian. This is a measure statement, independent of tensor rank. -/
theorem same_affine_coordinate_pushes_volume_by_its_original_determinant
    (b : AffineSpace4) (L : AffineSpace4 ≃L[ℝ] AffineSpace4) :
    Measure.map (actualAffineCoordinateEquiv b L) volume =
      ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹) •
        (volume : Measure AffineSpace4) := by
  have hdet : LinearMap.det L.toLinearEquiv.toLinearMap ≠ 0 := L.toLinearEquiv.isUnit_det'.ne_zero
  have hL : Measure.map L (volume : Measure AffineSpace4) =
      ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹) • volume := by
    simpa only [abs_inv, LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv] using
      Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure AffineSpace4) hdet
  have htrans : Measurable (fun z : AffineSpace4 => b + z) :=
    (continuous_const.add continuous_id).measurable
  change Measure.map ((fun z : AffineSpace4 => b + z) ∘ L) volume = _
  rw [← Measure.map_map htrans L.continuous.measurable,
    hL,Measure.map_smul _ htrans.aemeasurable,
    (measurePreserving_add_left (volume : Measure AffineSpace4) b).map_eq]

/-- The literal affine determinant cancels in the pushed physical density,
including an arbitrary restriction. No global measurability premise is added
to the density outside its original chart. -/
theorem same_affine_coordinate_pushes_its_actual_restricted_density
    (b : AffineSpace4) (L : AffineSpace4 ≃L[ℝ] AffineSpace4)
    (O : Set AffineSpace4) (ρ : AffineSpace4 → ℝ≥0∞) :
    let e := actualAffineCoordinateEquiv b L
    let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
    Measure.map e ((volume.restrict O).withDensity
        (fun x => ENNReal.ofReal jac * ρ (e x))) =
      (volume.restrict (e '' O)).withDensity ρ := by
  intro e jac
  have hjac : 0 < jac := abs_pos.mpr L.toLinearEquiv.isUnit_det'.ne_zero
  let em := e.toMeasurableEquiv
  have hMap : Measure.map em (volume.restrict O) =
      ENNReal.ofReal jac⁻¹ • (volume.restrict (em '' O)) := by
    have h := (em.restrict_map (volume : Measure AffineSpace4) (em '' O)).symm
    rw [Set.preimage_image_eq _ em.injective] at h
    have hVolume : Measure.map em (volume : Measure AffineSpace4) =
        ENNReal.ofReal jac⁻¹ • volume :=
      same_affine_coordinate_pushes_volume_by_its_original_determinant b L
    rw [hVolume, Measure.restrict_smul] at h
    exact h
  change Measure.map em ((volume.restrict O).withDensity
      (fun x => ENNReal.ofReal jac * ρ (em x))) =
    (volume.restrict (em '' O)).withDensity ρ
  rw [measurableEquiv_map_withDensity,hMap]
  have hDensity : (fun z => ENNReal.ofReal jac * ρ (em (em.symm z))) =
      ENNReal.ofReal jac • ρ := by
    funext z
    simp only [MeasurableEquiv.apply_symm_apply,Pi.smul_apply,smul_eq_mul]
  rw [hDensity,withDensity_smul_measure,
    withDensity_smul' _ _ ENNReal.ofReal_ne_top,smul_smul]
  have hCancel : ENNReal.ofReal jac⁻¹ * ENNReal.ofReal jac = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hjac.le),inv_mul_cancel₀ hjac.ne',ENNReal.ofReal_one]
  rw [hCancel,one_smul]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
