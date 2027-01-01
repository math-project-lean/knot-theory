import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01SeamReflectionJacobian
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

def actualSeamSideLinear (side : Bool) : ((Fin 3 → ℝ) × ℝ) →L[ℝ] ((Fin 3 → ℝ) × ℝ) :=
  if side then ContinuousLinearMap.id ℝ _ else signedSeamReflection4

theorem actualSeamSideLinear_apply (side : Bool) (u : (Fin 3 → ℝ) × ℝ) :
    actualSeamSideLinear side u = (u.1,signedNormal side u.2) := by
  cases side <;> rfl

theorem actualSeamSideLinear_det (side : Bool) :
    (actualSeamSideLinear side).toLinearMap.det = if side then 1 else -1 := by
  cases side
  · exact signedSeamReflection4_det
  · exact LinearMap.det_id

/-- Both actual seam and interior charts use the SAME ordered tangent/normal
split. Its conjugate cancels; only the actual reflected side contributes -1. -/
theorem actualSeamMixedLinear_det (side : Bool)
    (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
    (tangentNormalSplit4.toContinuousLinearMap.comp
      (L.comp (tangentNormalSplit4.symm.toContinuousLinearMap.comp
        (actualSeamSideLinear side)))).toLinearMap.det =
      L.toLinearMap.det * (if side then 1 else -1) := by
  have hc := LinearMap.det_conj L.toLinearMap tangentNormalSplit4.toLinearEquiv
  have he : (tangentNormalSplit4.toContinuousLinearMap.comp
      (L.comp (tangentNormalSplit4.symm.toContinuousLinearMap.comp
        (actualSeamSideLinear side)))).toLinearMap =
      (tangentNormalSplit4.toLinearEquiv.toLinearMap.comp
        (L.toLinearMap.comp tangentNormalSplit4.symm.toLinearEquiv.toLinearMap)).comp
          (actualSeamSideLinear side).toLinearMap := rfl
  rw [he,LinearMap.det_comp]
  have hc' : (tangentNormalSplit4.toLinearEquiv.toLinearMap.comp
        (L.toLinearMap.comp tangentNormalSplit4.symm.toLinearEquiv.toLinearMap)).det = L.toLinearMap.det := hc
  rw [hc',actualSeamSideLinear_det]

#print axioms actualSeamSideLinear_det
#print axioms actualSeamMixedLinear_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
