import P026FoundationGG30
import P026GeneralCartan

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Connection P026ArrowCurvature
universe u v
variable {V : Type u} {W : Type v}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Constant exact fibre readback commutes with the actual dA+[A,A]
construction; the coefficient here is GG30's literal conjugate coefficient. -/
theorem conjugateCurvature_read (e : V ≃ₗᵢ[ℝ] W) (A : LocalCoefficients W)
    (z v w : Model 4) (hA : DifferentiableAt ℝ A z) (a : V) :
    e (operatorCurvature (conjugateCoefficients e A) z v w a) =
      operatorCurvature A z v w (e a) := by
  have hnew : DifferentiableAt ℝ (conjugateCoefficients e A) z :=
    (differentiableAt_const (conjugateEndomorphism e)).clm_comp hA
  have hc : ∀ᶠ y in 𝓝 z, ∀ b a,
      A y (fderiv ℝ (fun q : Model 4 => q) y b)
        (e.toContinuousLinearEquiv.toContinuousLinearMap a) =
      e.toContinuousLinearEquiv.toContinuousLinearMap (conjugateCoefficients e A y b a) -
        fderiv ℝ (fun _ : Model 4 => e.toContinuousLinearEquiv.toContinuousLinearMap) y b a := by
    filter_upwards [] with y
    intro b a
    simp [conjugateCoefficients_apply]
  have h := curvature_change (conjugateCoefficients e A) A (fun q : Model 4 => q)
    (fun _ => e.toContinuousLinearEquiv.toContinuousLinearMap) z hnew hA
    contDiffAt_id contDiffAt_const hc v w a
  have hid : fderiv ℝ (fun q : Model 4 => q) z = ContinuousLinearMap.id ℝ (Model 4) :=
    (hasFDerivAt_id z).fderiv
  rw [hid] at h
  simpa only [operatorCurvature_apply, ContinuousLinearMap.id_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe] using h.symm

theorem conjugateCurvature_operator (e : V ≃ₗᵢ[ℝ] W) (A : LocalCoefficients W)
    (z v w : Model 4) (hA : DifferentiableAt ℝ A z) :
    operatorCurvature (conjugateCoefficients e A) z v w =
      conjugateEndomorphism e (operatorCurvature A z v w) := by
  apply ContinuousLinearMap.ext
  intro a
  apply e.injective
  rw [conjugateCurvature_read e A z v w hA, conjugateEndomorphism_apply,
    e.apply_symm_apply]

#print axioms conjugateCurvature_operator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
