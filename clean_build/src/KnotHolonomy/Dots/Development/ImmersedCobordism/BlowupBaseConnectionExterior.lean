import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupChartUnitConnection
import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupCompactFormClosed

/-! # Exterior derivative of the genuine base unit-frame coefficient -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupBaseConnectionCovector (v : ℂ × ℂ) : (ℂ × ℂ) →L[ℝ] ℝ :=
  (tautologicalLocalConnectionForm v.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)

theorem blowupBaseConnectionCovector_smooth : ContDiff ℝ ∞ blowupBaseConnectionCovector :=
  (tautologicalLocalConnectionForm_smooth.comp contDiff_fst).clm_comp contDiff_const

def blowupBaseConnectionOneForm (v : ℂ × ℂ) : (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℂ) ℝ (0 : Fin 1) (blowupBaseConnectionCovector v)

theorem blowupBaseConnectionOneForm_smooth : ContDiff ℝ ∞ blowupBaseConnectionOneForm :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ × ℂ) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.contDiff.comp
    blowupBaseConnectionCovector_smooth

theorem blowupBaseConnectionCovector_evaluation_fderiv (v h k : ℂ × ℂ) :
    fderiv ℝ (fun w => blowupBaseConnectionCovector w h) v k =
      tautologicalLocalConnectionDifferential v.1 k.1 h.1 := by
  have hd := ((tautologicalLocalConnectionForm_hasFDerivAt v.1).comp v
    (hasFDerivAt_fst (𝕜 := ℝ))).clm_apply (hasFDerivAt_const (x := v) h.1)
  change HasFDerivAt (fun w => blowupBaseConnectionCovector w h) _ v at hd
  rw [hd.fderiv]
  change tautologicalLocalConnectionForm v.1 0 + tautologicalLocalConnectionDifferential v.1 k.1 h.1 = _
  rw [map_zero, zero_add]

theorem blowupBaseConnectionOneForm_extDeriv_north (v : ℂ × ℂ) :
    extDeriv blowupBaseConnectionOneForm v =
      (2 * Real.pi) • localBlowupTwoFormChart localBlowupBaseAreaForm northBlowupFrom v := by
  apply ContinuousAlternatingMap.ext
  intro t
  rw [extDeriv_apply (blowupBaseConnectionOneForm_smooth.differentiable (by simp) v)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, pow_zero,
    pow_one, one_smul, neg_smul, zero_add, add_zero]
  change fderiv ℝ (fun w => blowupBaseConnectionCovector w (t 1)) v (t 0) -
    fderiv ℝ (fun w => blowupBaseConnectionCovector w (t 0)) v (t 1) = _
  rw [blowupBaseConnectionCovector_evaluation_fderiv,
    blowupBaseConnectionCovector_evaluation_fderiv, localBlowupBaseAreaChart_north]
  change tautologicalLocalConnectionDifferential v.1 (t 0).1 (t 1).1 -
    tautologicalLocalConnectionDifferential v.1 (t 1).1 (t 0).1 =
      (2 * Real.pi) * exceptionalSphereAreaChart northSphere v.1
        (fun i => (t i).1)
  have ht : (fun i => (t i).1) = ![(t 0).1,(t 1).1] := by
    funext i
    fin_cases i <;> rfl
  rw [ht, exceptionalSphereAreaChart_north_curvature, tautologicalLocalCurvatureValue,
    tautologicalLocalConnectionForm_fderiv]
  field_simp [Real.pi_ne_zero]

theorem blowupBaseConnectionOneForm_extDeriv_south (v : ℂ × ℂ) :
    extDeriv blowupBaseConnectionOneForm v =
      (2 * Real.pi) • localBlowupTwoFormChart localBlowupBaseAreaForm southBlowupFrom v := by
  rw [blowupBaseConnectionOneForm_extDeriv_north,
    localBlowupBaseAreaChart_north, localBlowupBaseAreaChart_south,
    exceptionalSphereAreaChart_north, exceptionalSphereAreaChart_south]

end KnotHolonomy.Dots.Development.ImmersedCobordism
