import P026FullCurvatureTransport

/-! The actual native arrow is only required to be an isometry on its open
source. The curvature proof uses its literal continuous linear map field,
and the isometry at the point where the two-slot value is evaluated. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020 NativeCoverCoefficientCurvature
open NativeWeakCurvatureConstruction NativeAdjointCurvatureRecovery
open P026Connection P026ArrowCurvature Geometry.GG32Recovery
universe u v
variable {V : Type u} {W : Type v}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem coordinateCurvature_change_clm
    (eV : V ≃ₗᵢ[ℝ] AdjointModel) (eW : W ≃ₗᵢ[ℝ] AdjointModel)
    (A B : CoverCoefficients) (f : Model 4 → Model 4)
    (E : Model 4 → V →L[ℝ] W) (z : Model 4)
    (e : V ≃ₗᵢ[ℝ] W) (he : E z = e.toContinuousLinearEquiv.toContinuousLinearMap)
    (hA : DifferentiableAt ℝ A z) (hB : DifferentiableAt ℝ B (f z))
    (hf : ContDiffAt ℝ ∞ f z)
    (hE : ContDiffAt ℝ ∞ E z)
    (hchange : ∀ᶠ y in 𝓝 z, ∀ w a,
      conjugateCoefficients eW B (f y) (fderiv ℝ f y w) (E y a) =
        E y (conjugateCoefficients eV A y w a) -
          fderiv ℝ E y w a)
    (hbracket : ∀ a b, eW (E z (eV.symm (actualCommutator SU2Model a b))) =
      actualCommutator SU2Model (eW (E z (eV.symm a))) (eW (E z (eV.symm b))))
    (v w : Model 4) :
    coordinateCurvature eW B (f z) ![fderiv ℝ f z v, fderiv ℝ f z w] =
      E z (coordinateCurvature eV A z ![v, w]) := by
  have hVA : DifferentiableAt ℝ (conjugateCoefficients eV A) z :=
    (differentiableAt_const (conjugateEndomorphism eV)).clm_comp hA
  have hWB : DifferentiableAt ℝ (conjugateCoefficients eW B) (f z) :=
    (differentiableAt_const (conjugateEndomorphism eW)).clm_comp hB
  have h := curvature_change (conjugateCoefficients eV A) (conjugateCoefficients eW B) f
    E z
    hVA hWB hf hE hchange v w
  let ρ : AdjointModel ≃ₗᵢ[ℝ] AdjointModel := (eV.symm.trans e).trans eW
  have hop (a : AdjointModel) :
      operatorCurvature B (f z) (fderiv ℝ f z v) (fderiv ℝ f z w) (ρ a) =
        ρ (operatorCurvature A z v w a) := by
    have h' : eW (operatorCurvature (conjugateCoefficients eW B) (f z)
        (fderiv ℝ f z v) (fderiv ℝ f z w) (E z (eV.symm a))) =
        eW (E z (operatorCurvature (conjugateCoefficients eV A) z v w (eV.symm a))) := by
      simpa only [operatorCurvature_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        ContinuousLinearEquiv.coe_coe] using congrArg eW (h (eV.symm a))
    rw [conjugateCurvature_read eW B (f z) _ _ hB] at h'
    have ha := conjugateCurvature_read eV A z v w hA (eV.symm a)
    rw [LinearIsometryEquiv.apply_symm_apply] at ha
    have har : operatorCurvature (conjugateCoefficients eV A) z v w (eV.symm a) =
        eV.symm (operatorCurvature A z v w a) := by
      apply eV.injective
      simpa only [LinearIsometryEquiv.apply_symm_apply] using ha
    rw [har] at h'
    change operatorCurvature B (f z) (fderiv ℝ f z v) (fderiv ℝ f z w) (eW (e (eV.symm a))) =
      eW (e (eV.symm (operatorCurvature A z v w a)))
    simpa only [he, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe] using h'
  have hbracketρ : ∀ a b, ρ (actualCommutator SU2Model a b) =
      actualCommutator SU2Model (ρ a) (ρ b) := by
    change ∀ a b, eW (e (eV.symm (actualCommutator SU2Model a b))) =
      actualCommutator SU2Model (eW (e (eV.symm a))) (eW (e (eV.symm b)))
    simpa only [he, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe] using hbracket
  have hr := curvatureRecovery_natural ρ hbracketρ _ _ hop
  apply eW.injective
  change eW (eW.symm (curvatureFromCoefficients B (f z)
    ![fderiv ℝ f z v, fderiv ℝ f z w])) =
      eW (E z (eV.symm (curvatureFromCoefficients A z ![v, w])))
  rw [LinearIsometryEquiv.apply_symm_apply]
  rw [he]
  exact hr

#print axioms coordinateCurvature_change_clm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
