import P026CoefficientCurvatureConjugation
import P026CurvatureTensor
import P026RecoveryBasis
import P026TensorTransport

/-! Differentiate the actual coefficient change once, then apply the
faithful native adjoint recovery. This packages all ordinary, retained,
and cap arrows without introducing curvature covariance as a premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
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

local instance endGroup : NormedAddCommGroup ModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance endSpace : NormedSpace ℝ ModelEnd := ContinuousLinearMap.toNormedSpace
local instance coeffGroup : NormedAddCommGroup (Model 4 →L[ℝ] ModelEnd) := ContinuousLinearMap.toNormedAddCommGroup
local instance coeffSpace : NormedSpace ℝ (Model 4 →L[ℝ] ModelEnd) := ContinuousLinearMap.toNormedSpace

/-- Both base slots are literal fderiv slots; E is the actual variable
fibre isometry whose derivative occurs in the connection change law. -/
theorem recoveredCurvature_change (A B : CoverCoefficients) (f : Model 4 → Model 4)
    (E : Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel) (z : Model 4)
    (hA : DifferentiableAt ℝ A z) (hB : DifferentiableAt ℝ B (f z))
    (hf : ContDiffAt ℝ ∞ f z)
    (hE : ContDiffAt ℝ ∞ (fun y => (E y).toContinuousLinearEquiv.toContinuousLinearMap) z)
    (hchange : ∀ᶠ y in 𝓝 z, ∀ w a,
      B (f y) (fderiv ℝ f y w) (E y a) = E y (A y w a) -
        fderiv ℝ (fun t => (E t).toContinuousLinearEquiv.toContinuousLinearMap) y w a)
    (hbracket : ∀ a b, E z (actualCommutator SU2Model a b) =
      actualCommutator SU2Model (E z a) (E z b)) (v w : Model 4) :
    curvatureFromCoefficients B (f z) ![fderiv ℝ f z v, fderiv ℝ f z w] =
      E z (curvatureFromCoefficients A z ![v, w]) := by
  have h := curvature_change A B f
    (fun y => (E y).toContinuousLinearEquiv.toContinuousLinearMap) z
    hA hB hf hE hchange v w
  have hop : ∀ a, operatorCurvature B (f z) (fderiv ℝ f z v) (fderiv ℝ f z w) (E z a) =
      E z (operatorCurvature A z v w a) := by
    intro a
    simpa only [operatorCurvature_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe] using h a
  exact curvatureRecovery_natural (E z) hbracket _ _ hop

theorem recoveredCurvature_change_all_slots (A B : CoverCoefficients) (f : Model 4 → Model 4)
    (E : Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel) (z : Model 4)
    (hA : DifferentiableAt ℝ A z) (hB : DifferentiableAt ℝ B (f z))
    (hf : ContDiffAt ℝ ∞ f z)
    (hE : ContDiffAt ℝ ∞ (fun y => (E y).toContinuousLinearEquiv.toContinuousLinearMap) z)
    (hchange : ∀ᶠ y in 𝓝 z, ∀ w a,
      B (f y) (fderiv ℝ f y w) (E y a) = E y (A y w a) -
        fderiv ℝ (fun t => (E t).toContinuousLinearEquiv.toContinuousLinearMap) y w a)
    (hbracket : ∀ a b, E z (actualCommutator SU2Model a b) =
      actualCommutator SU2Model (E z a) (E z b)) (v : Fin 2 → Model 4) :
    curvatureFromCoefficients B (f z) (fun i => fderiv ℝ f z (v i)) =
      E z (curvatureFromCoefficients A z v) := by
  have h := recoveredCurvature_change A B f E z hA hB hf hE hchange hbracket (v 0) (v 1)
  have hv : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
  have hfv : ![fderiv ℝ f z (v 0), fderiv ℝ f z (v 1)] =
      (fun i => fderiv ℝ f z (v i)) := by funext i; fin_cases i <;> rfl
  rwa [hv, hfv] at h

section DifferentFibres
universe u v
variable {V : Type u} {W : Type v}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Literal curvature in a chart's original fibre, through its fixed
original isometric coordinates. -/
def coordinateCurvature (e : V ≃ₗᵢ[ℝ] AdjointModel) (A : CoverCoefficients) (z : Model 4) :
    ContinuousAlternatingMap ℝ (Model 4) V (Fin 2) :=
  e.symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
    (curvatureFromCoefficients A z)

theorem coordinateCurvature_apply (e : V ≃ₗᵢ[ℝ] AdjointModel) (A : CoverCoefficients)
    (z : Model 4) (w : Fin 2 → Model 4) :
    coordinateCurvature e A z w = e.symm (curvatureFromCoefficients A z w) := rfl

theorem coordinateCurvature_smooth (e : V ≃ₗᵢ[ℝ] AdjointModel) (A : CoverCoefficients)
    (U : Set (Model 4)) (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (coordinateCurvature e A) U := by
  exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (Model 4) AdjointModel V (Fin 2)
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp_contDiffOn
      (curvatureFromCoefficients_smooth A U hU hA)

/-- Different chart fibres use their actual isometries. Only the actual
connection change and bracket preservation are inputs to this internal
calculus theorem; its curvature law is derived. -/
theorem coordinateCurvature_change
    (eV : V ≃ₗᵢ[ℝ] AdjointModel) (eW : W ≃ₗᵢ[ℝ] AdjointModel)
    (A B : CoverCoefficients) (f : Model 4 → Model 4)
    (E : Model 4 → V ≃ₗᵢ[ℝ] W) (z : Model 4)
    (hA : DifferentiableAt ℝ A z) (hB : DifferentiableAt ℝ B (f z))
    (hf : ContDiffAt ℝ ∞ f z)
    (hE : ContDiffAt ℝ ∞ (fun y => (E y).toContinuousLinearEquiv.toContinuousLinearMap) z)
    (hchange : ∀ᶠ y in 𝓝 z, ∀ w a,
      conjugateCoefficients eW B (f y) (fderiv ℝ f y w) (E y a) =
        E y (conjugateCoefficients eV A y w a) -
          fderiv ℝ (fun t => (E t).toContinuousLinearEquiv.toContinuousLinearMap) y w a)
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
    (fun y => (E y).toContinuousLinearEquiv.toContinuousLinearMap) z
    hVA hWB hf hE hchange v w
  let ρ : AdjointModel ≃ₗᵢ[ℝ] AdjointModel := (eV.symm.trans (E z)).trans eW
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
    exact h'
  have hr := curvatureRecovery_natural ρ hbracket _ _ hop
  apply eW.injective
  change eW (eW.symm (curvatureFromCoefficients B (f z)
    ![fderiv ℝ f z v, fderiv ℝ f z w])) =
      eW (E z (eV.symm (curvatureFromCoefficients A z ![v, w])))
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact hr
end DifferentFibres

#print axioms recoveredCurvature_change_all_slots
#print axioms coordinateCurvature_change
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
