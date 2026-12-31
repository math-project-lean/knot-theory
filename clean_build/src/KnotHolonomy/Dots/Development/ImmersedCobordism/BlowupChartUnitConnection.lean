import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupChartLineConnection

/-! # Actual full-chart unit sections and their connection coefficients -/
noncomputable section
open Set Function Bundle Manifold
open scoped ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupNorthChartUnitSection (v : ℂ × ℂ) : BlowupLineFiber (northBlowupFrom v) :=
  ⟨tautologicalNorthUnitValue v.1, tautologicalNorthUnitValue_mem v.1⟩

def blowupSouthChartUnitSection (v : ℂ × ℂ) : BlowupLineFiber (southBlowupFrom v) :=
  ⟨tautologicalSouthUnitValue v.1, tautologicalSouthUnitValue_mem v.1⟩

theorem blowupNorthChartUnitSection_unit (v : ℂ × ℂ) :
    physicalHermitian (blowupNorthChartUnitSection v).val (blowupNorthChartUnitSection v).val = 1 := by
  rw [physicalHermitian_self]
  change ((‖complexFour (tautologicalNorthUnitValue v.1)‖ ^ 2 : ℝ) : ℂ) = 1
  rw [tautologicalNorthUnitValue_norm, Complex.ofReal_one]

theorem blowupSouthChartUnitSection_unit (v : ℂ × ℂ) :
    physicalHermitian (blowupSouthChartUnitSection v).val (blowupSouthChartUnitSection v).val = 1 := by
  rw [physicalHermitian_self]
  change ((‖complexFour (tautologicalSouthUnitValue v.1)‖ ^ 2 : ℝ) : ℂ) = 1
  rw [tautologicalSouthUnitValue_norm, Complex.ofReal_one]

theorem blowupNorthChartUnitSection_projected_coefficient (v h : ℂ × ℂ) :
    physicalHermitian (blowupNorthChartUnitSection v).val
      (tautologicalProjection (localBlowupSphere (northBlowupFrom v))
        (fderiv ℝ (fun w => (blowupNorthChartUnitSection w).val) v h)) =
      Complex.I * (tautologicalLocalConnectionForm v.1 h.1 : ℝ) := by
  have hd := ((tautologicalNorthUnitValue_hasFDerivAt v.1).comp v
    (hasFDerivAt_fst (𝕜 := ℝ))).fderiv
  change fderiv ℝ (fun w => (blowupNorthChartUnitSection w).val) v = _ at hd
  rw [hd]
  change physicalHermitian (tautologicalNorthUnitValue v.1)
    (tautologicalProjection (northSphere v.1) (tautologicalNorthUnitDifferential v.1 h.1)) = _
  rw [← tautologicalNorthUnitValue_fderiv]
  exact tautologicalNorthProjectedCoefficient_unitary v.1 h.1

theorem blowupSouthChartUnitSection_projected_coefficient (v h : ℂ × ℂ) :
    physicalHermitian (blowupSouthChartUnitSection v).val
      (tautologicalProjection (localBlowupSphere (southBlowupFrom v))
        (fderiv ℝ (fun w => (blowupSouthChartUnitSection w).val) v h)) =
      Complex.I * (tautologicalLocalConnectionForm v.1 h.1 : ℝ) := by
  have hd := ((tautologicalSouthUnitValue_hasFDerivAt v.1).comp v
    (hasFDerivAt_fst (𝕜 := ℝ))).fderiv
  change fderiv ℝ (fun w => (blowupSouthChartUnitSection w).val) v = _ at hd
  rw [hd]
  change physicalHermitian (tautologicalSouthUnitValue v.1)
    (tautologicalProjection (southSphere v.1) (tautologicalSouthUnitDifferential v.1 h.1)) = _
  rw [← tautologicalSouthUnitValue_fderiv]
  exact tautologicalSouthProjectedCoefficient_unitary v.1 h.1

def blowupChartConnectionForm (b : ℝ) (φ : (ℂ × ℂ) → LocalBlowup) (v : ℂ × ℂ) :
    (ℂ × ℂ) →L[ℝ] ℝ :=
  (tautologicalLocalConnectionForm v.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) -
    blowupLineCorrectionChart b φ v

theorem blowupChartLineDerivative_unit_coefficient (b : ℝ) (φ : (ℂ × ℂ) → LocalBlowup)
    (e : ∀ v : ℂ × ℂ, BlowupLineFiber (φ v)) (v h : ℂ × ℂ)
    (he : physicalHermitian (e v).val (e v).val = 1)
    (hc : physicalHermitian (e v).val (tautologicalProjection (localBlowupSphere (φ v))
      (fderiv ℝ (fun w => (e w).val) v h)) = Complex.I * (tautologicalLocalConnectionForm v.1 h.1 : ℝ)) :
    blowupChartLineDerivative b φ e v h =
      (Complex.I * (blowupChartConnectionForm b φ v h : ℝ)) • e v := by
  have hr := tautological_unit_reconstruct (localBlowupSphere (φ v)) (e v) he
    (blowupLineProjectionToFiber (φ v) (fderiv ℝ (fun w => (e w).val) v h))
  change physicalHermitian (e v).val (tautologicalProjection (localBlowupSphere (φ v))
    (fderiv ℝ (fun w => (e w).val) v h)) • e v =
      blowupLineProjectionToFiber (φ v) (fderiv ℝ (fun w => (e w).val) v h) at hr
  rw [hc] at hr
  change blowupLineProjectionToFiber (φ v) (fderiv ℝ (fun w => (e w).val) v h) -
    blowupLineCorrectionChart b φ v h • (Complex.I • e v) = _
  rw [← hr, ← smul_assoc, Complex.real_smul, ← sub_smul]
  congr 1
  change Complex.I * (tautologicalLocalConnectionForm v.1 h.1 : ℝ) -
    (blowupLineCorrectionChart b φ v h : ℝ) * Complex.I =
      Complex.I * ((tautologicalLocalConnectionForm v.1 h.1 - blowupLineCorrectionChart b φ v h : ℝ) : ℂ)
  push_cast
  ring

theorem blowupNorthChartUnitSection_connection (b : ℝ) (v h : ℂ × ℂ) :
    blowupChartLineDerivative b northBlowupFrom blowupNorthChartUnitSection v h =
      (Complex.I * (blowupChartConnectionForm b northBlowupFrom v h : ℝ)) • blowupNorthChartUnitSection v :=
  blowupChartLineDerivative_unit_coefficient b northBlowupFrom blowupNorthChartUnitSection v h
    (blowupNorthChartUnitSection_unit v) (blowupNorthChartUnitSection_projected_coefficient v h)

theorem blowupSouthChartUnitSection_connection (b : ℝ) (v h : ℂ × ℂ) :
    blowupChartLineDerivative b southBlowupFrom blowupSouthChartUnitSection v h =
      (Complex.I * (blowupChartConnectionForm b southBlowupFrom v h : ℝ)) • blowupSouthChartUnitSection v :=
  blowupChartLineDerivative_unit_coefficient b southBlowupFrom blowupSouthChartUnitSection v h
    (blowupSouthChartUnitSection_unit v) (blowupSouthChartUnitSection_projected_coefficient v h)

end KnotHolonomy.Dots.Development.ImmersedCobordism
