import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupAngularChartRegularity
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! # Genuine derivative of the actual angular-chart covectors -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem blowupAngularCoordinate_evaluation_fderiv (v h k : ℂ × ℂ) (hu : v.2 ≠ 0) :
    fderiv ℝ (fun w => blowupAngularCoordinateForm w h) v k =
      ((-((v.2 ^ 2)⁻¹) * k.2 * h.2).im +
        (tautologicalLocalConnectionDifferential v.1 k.1) h.1) / (2 * Real.pi) := by
  have hi := (tautologicalReciprocal_hasFDerivAt v.2 hu).comp v (hasFDerivAt_snd (𝕜 := ℝ))
  have hl := Complex.imCLM.hasFDerivAt.comp v (hi.mul (hasFDerivAt_const (x := v) h.2))
  have hb := ((tautologicalLocalConnectionForm_hasFDerivAt v.1).comp v
    (hasFDerivAt_fst (𝕜 := ℝ))).clm_apply (hasFDerivAt_const (x := v) h.1)
  have hf := (hl.add hb).const_smul (1 / (2 * Real.pi))
  change HasFDerivAt (fun w => blowupAngularCoordinateForm w h) _ v at hf
  rw [hf.fderiv]
  change (1 / (2 * Real.pi)) *
    ((v.2⁻¹ * 0 + h.2 * (-((v.2 ^ 2)⁻¹) * k.2)).im +
      ((tautologicalLocalConnectionForm v.1) 0 + (tautologicalLocalConnectionDifferential v.1 k.1) h.1)) = _
  simp only [mul_zero, zero_add, map_zero]
  have he : h.2 * (-((v.2 ^ 2)⁻¹) * k.2) = -((v.2 ^ 2)⁻¹) * k.2 * h.2 := by ring
  rw [he]
  ring

/-- Antisymmetrizing the actual scalar evaluation derivatives gives the actual
outward sphere form, with the positive dη sign. -/
theorem blowupAngularCoordinate_antisymmetric (v h k : ℂ × ℂ) (hu : v.2 ≠ 0) :
    fderiv ℝ (fun w => blowupAngularCoordinateForm w k) v h -
      fderiv ℝ (fun w => blowupAngularCoordinateForm w h) v k =
        exceptionalSphereAreaChart northSphere v.1 ![h.1,k.1] := by
  rw [blowupAngularCoordinate_evaluation_fderiv v k h hu,
    blowupAngularCoordinate_evaluation_fderiv v h k hu,
    exceptionalSphereAreaChart_north_curvature, tautologicalLocalCurvatureValue,
    tautologicalLocalConnectionForm_fderiv]
  have he : -((v.2 ^ 2)⁻¹) * h.2 * k.2 = -((v.2 ^ 2)⁻¹) * k.2 * h.2 := by ring
  rw [he]
  ring

def blowupAngularCoordinateOneForm (v : ℂ × ℂ) : (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℂ) ℝ (0 : Fin 1) (blowupAngularCoordinateForm v)

theorem blowupAngularCoordinateOneForm_smoothAt (v : ℂ × ℂ) (hu : v.2 ≠ 0) :
    ContDiffAt ℝ ∞ blowupAngularCoordinateOneForm v :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ × ℂ) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.contDiff.contDiffAt.comp v
    (blowupAngularCoordinateForm_smoothAt v hu)

/-- Literal library exterior derivative of the angular one-form. -/
theorem blowupAngularCoordinate_extDeriv (v : ℂ × ℂ) (hu : v.2 ≠ 0) :
    extDeriv blowupAngularCoordinateOneForm v =
      (exceptionalSphereAreaChart northSphere v.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ ℂ ℂ) := by
  apply ContinuousAlternatingMap.ext
  intro t
  rw [extDeriv_apply ((blowupAngularCoordinateOneForm_smoothAt v hu).differentiableAt (by simp))]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, pow_zero, pow_one,
    one_smul, neg_smul, zero_add, add_zero, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change fderiv ℝ (fun w => blowupAngularCoordinateForm w (t 1)) v (t 0) -
    fderiv ℝ (fun w => blowupAngularCoordinateForm w (t 0)) v (t 1) = _
  rw [blowupAngularCoordinate_antisymmetric v (t 0) (t 1) hu]
  congr 1
  funext i
  fin_cases i <;> rfl


def localBlowupAngularOneChart (φ : (ℂ × ℂ) → LocalBlowup) (v : ℂ × ℂ) :
    (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℂ) ℝ (0 : Fin 1) (localBlowupAngularChart φ v)

theorem localBlowupAngularOneChart_north_extDeriv (v : ℂ × ℂ) (hu : v.2 ≠ 0) :
    extDeriv (localBlowupAngularOneChart northBlowupFrom) v =
      (exceptionalSphereAreaChart northSphere v.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ ℂ ℂ) := by
  have he : localBlowupAngularOneChart northBlowupFrom =ᶠ[𝓝 v] blowupAngularCoordinateOneForm := by
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hu] with w hw
    unfold localBlowupAngularOneChart blowupAngularCoordinateOneForm
    rw [localBlowupAngularChart_north_eq w hw]
  rw [he.extDeriv_eq]
  exact blowupAngularCoordinate_extDeriv v hu

theorem localBlowupAngularOneChart_south_extDeriv (v : ℂ × ℂ) (hu : v.2 ≠ 0) :
    extDeriv (localBlowupAngularOneChart southBlowupFrom) v =
      (exceptionalSphereAreaChart southSphere v.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ ℂ ℂ) := by
  have he : localBlowupAngularOneChart southBlowupFrom =ᶠ[𝓝 v] blowupAngularCoordinateOneForm := by
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hu] with w hw
    unfold localBlowupAngularOneChart blowupAngularCoordinateOneForm
    rw [localBlowupAngularChart_south_eq w hw]
  rw [he.extDeriv_eq, blowupAngularCoordinate_extDeriv v hu,
    exceptionalSphereAreaChart_north, exceptionalSphereAreaChart_south]


end KnotHolonomy.Dots.Development.ImmersedCobordism
