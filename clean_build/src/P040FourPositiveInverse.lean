import P040FourOrientation

/-! The exact native CT04 corrected chart has a positive physical
inverse tangent frame, for every original smooth four-orientation. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
open Set Function Filter Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040FourOrientation
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open CT04ActualOriginalAmbientSmoothMarkCoherence
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E4 Y]
variable [IsManifold 𝓘(ℝ,E4) ∞ Y] [T2Space Y]

lemma nativeFourChart_inverse_derivative (p : Y) :
    HasMFDerivAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) (chartAt E4 p).symm
      (chartAt E4 p p) (ContinuousLinearMap.id ℝ E4) := by
  have h := (mdifferentiableWithinAt_extChartAt_symm (I:=𝓘(ℝ,E4))
    ((extChartAt 𝓘(ℝ,E4) p).map_source (mem_extChartAt_source p))).hasMFDerivWithinAt
  rw [mfderivWithin_range_extChartAt_symm] at h
  have hh := h.hasMFDerivAt (by simp)
  simpa [extChartAt,OpenPartialHomeomorph.extend,ModelWithCorners.toPartialEquiv] using! hh

theorem fourPointChart_inverse_derivative (O : SmoothOrientation (n:=4) Y) (p : Y) :
    HasMFDerivAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) (fourPointChart O p).symm
      (fourPointChart O p p) (fourPointCorrection O p).symm.toContinuousLinearMap := by
  let R := fourPointCorrection O p
  have he : R.symm (fourPointChart O p p) = chartAt E4 p p := R.symm_apply_apply _
  have hc : HasMFDerivAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) (chartAt E4 p).symm
      (R.symm (fourPointChart O p p)) (ContinuousLinearMap.id ℝ E4) := by
    rw [he]
    exact nativeFourChart_inverse_derivative p
  have hr : HasMFDerivAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) R.symm
      (fourPointChart O p p) R.symm.toContinuousLinearMap := R.symm.hasFDerivAt.hasMFDerivAt
  simpa only [ContinuousLinearMap.id_comp] using! hc.comp (fourPointChart O p p) hr

lemma fourTopForm_linear_basis (O : SmoothOrientation (n:=4) Y) (p : Y) (L : E4 →L[ℝ] E4) :
    O.topForm p (fun i => L (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
      O.topForm p (EuclideanSpace.basisFun (Fin 4) ℝ) * L.det := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let A : E4 [⋀^Fin 4]→ₗ[ℝ] ℝ := (show E4 [⋀^Fin 4]→L[ℝ] ℝ from O.topForm p).toAlternatingMap
  change A (L.toLinearMap ∘ b) = A b * LinearMap.det L.toLinearMap
  calc
    A (L.toLinearMap ∘ b) = (A b • b.det) (L.toLinearMap ∘ b) :=
      congrArg (fun a : E4 [⋀^Fin 4]→ₗ[ℝ] ℝ => a (L.toLinearMap ∘ b)) (A.eq_smul_basis_det b)
    _ = A b * LinearMap.det L.toLinearMap := by
      simp only [AlternatingMap.smul_apply,smul_eq_mul,Module.Basis.det_comp,Module.Basis.det_self,mul_one]

theorem fourPointChart_inverse_positive (O : SmoothOrientation (n:=4) Y) (p : Y) :
    0 < O.topForm p (fun i => (fourPointCorrection O p).symm
      (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  let R := fourPointCorrection O p
  have cal := fourPointCorrection_pos O p
  have coeff := actualSmoothFourCoefficient_at_own_chart O p
  have hi : R.symm.toContinuousLinearMap.comp R.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ E4 := by
    apply ContinuousLinearMap.ext
    intro v
    exact R.symm_apply_apply v
  have det : R.symm.toContinuousLinearMap.det * R.toContinuousLinearMap.det = 1 := by
    have h := congrArg ContinuousLinearMap.det hi
    change LinearMap.det (R.symm.toLinearEquiv.toLinearMap.comp R.toLinearEquiv.toLinearMap) = _ at h
    change LinearMap.det (R.symm.toLinearEquiv.toLinearMap.comp R.toLinearEquiv.toLinearMap) =
      LinearMap.det (LinearMap.id : E4 →ₗ[ℝ] E4) at h
    rw [LinearMap.det_comp,LinearMap.det_id] at h
    exact h
  have ne : R.symm.toContinuousLinearMap.det ≠ 0 := by
    intro h
    rw [h,zero_mul] at det
    exact zero_ne_one det
  have pos := mul_pos cal (sq_pos_of_ne_zero ne)
  have hframe := fourTopForm_linear_basis O p R.symm.toContinuousLinearMap
  have algebra : (R.toContinuousLinearMap.det * physicalFourChartCoefficient O p p) *
      R.symm.toContinuousLinearMap.det ^ 2 =
      physicalFourChartCoefficient O p p * R.symm.toContinuousLinearMap.det := by
    linear_combination (physicalFourChartCoefficient O p p * R.symm.toContinuousLinearMap.det) * det
  have eq := algebra.trans
    (congrArg (fun a : ℝ => a * R.symm.toContinuousLinearMap.det) coeff)
  exact lt_of_lt_of_eq (eq ▸ pos) hframe.symm

#print axioms fourPointChart_inverse_derivative
#print axioms fourPointChart_inverse_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040FourOrientation
