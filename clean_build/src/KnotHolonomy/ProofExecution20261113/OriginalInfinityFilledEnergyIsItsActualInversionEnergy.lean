import KnotHolonomy.ProofExecution20261113.OriginalInfinityExteriorDataSupplyItsActualCompactEnergy
import KnotHolonomy.ProofExecution20261113.OriginalFilledBallEnergyExtendsAcrossItsActualCenter

noncomputable section

open Filter MeasureTheory Set
open scoped _root_.Topology ContDiff ENNReal Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalInfinityFilledEnergyIsItsActualInversionEnergy

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball μ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy (dilatedConnection originalCurvature)
open OriginalH1GaugeHasItsActualWeakSecondJet (MatrixThirdJet)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (weakJet)
open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapRelativeRow)
open OriginalFilledInfinityCurvatureHasItsActualWeakTests (pointwiseJetCurvature)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd actualGaugeRows matrixRead)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option linter.unusedVariables false in
def ExpectedWholeB2591 : Prop :=
  ∀ (R CG : ℝ) (scale cut : ℕ → ℝ) (sC : ℕ → ℕ)
    (Ainv : Fin 4 → E4 → V) (Finv : E4 → Fin 4 → Fin 4 → V)
    (U outside : ℕ → E4 → SU2) (outer soft : ℕ → Fin 4 → E4 → V)
    (softF : ℕ → E4 → Fin 4 → Fin 4 → V) (v : ℕ → MatrixThirdJet)
    (X₂ : Submodule ℝ (Jet 2)) (X₃ : Submodule ℝ (Jet 3)) (P₃₂ : X₃ →L[ℝ] X₂)
    (a : ℕ → Fin 4 → X₃) (a₄ : ℕ → Fin 4 → Lp V 4 μ) (energy : ℕ → ℝ) (energyLim : ℝ)
    (w : Fin 4 → X₂) (w₄ : Fin 4 → Lp V 4 μ) (Freg : E4 → Fin 4 → Fin 4 → V)
    (Breg : Fin 4 → E4 → V) (fInv : E4 → ℝ),
    let Pout := {x : E4 | x ≠ 0}
    let Wreg := Metric.ball (0 : E4) (1 / 8)
    let μreg := (volume : Measure E4).restrict Wreg
    let normA := fun n => dilatedConnection R (soft n)
    let baseCurv := fun x i j => R ^ 2 • Finv (R • x) i j
    0 < R → 0 ≤ CG → StrictMono sC → (∀ n, 0 < scale (sC n)) →
    Tendsto cut atTop (𝓝 0) →
    (∀ i, ContinuousOn (Ainv i) Pout) →
    (∀ i j, ContinuousOn (fun x => Finv x i j) Pout) →
    (∀ i j, ContinuousOn (fun x => Freg x i j) Wreg) →
    (∀ n, ContDiffOn ℝ ∞ (fun x : E4 => (outside (sC n) x : Matrix2)) Pout) →
    (∀ n i x, x ≠ 0 →
      direction (fun y => (outside (sC n) y : Matrix2)) i x =
        overlapRelativeRow (fun y => (outside (sC n) y : Matrix2)) (outer (sC n))
          (fun j y => scale (sC n) • Ainv j (scale (sC n) • y)) i x) →
    (∀ᶠ n in atTop, ∀ x : E4, 3 * cut (sC n) < ‖x‖ →
      (∀ i, soft (sC n) i x = (scale (sC n))⁻¹ • outer (sC n) i ((scale (sC n))⁻¹ • x)) ∧
      ∀ i j, softF (sC n) x i j =
        actualAd (outside (sC n) ((scale (sC n))⁻¹ • x)) (Finv x i j)) →
    (∀ n i j x, originalCurvature (normA (sC n)) i j x = R ^ 2 • softF (sC n) (R • x) i j) →
    (∀ n, weakJet (v (sC n)) ∧ Measurable (U (sC n)) ∧
      ((fun x : E4 => (v (sC n)).1 x) =ᵐ[μ] fun x => (U (sC n) x : Matrix2)) ∧
      (∀ᵐ x ∂μ, actualGaugeRows (U (sC n) x)
        (fun i => normA (sC n) i x) (fun k i => direction (normA (sC n) i) k x)
        (fun i => (v (sC n)).2.1 i x) (fun k i => (v (sC n)).2.2 i k x)
        (fun i => (a (sC n) i).val.1 x) (fun k i => (a (sC n) i).val.2 k x)) ∧
      (∀ᵐ x ∂μ, ∀ i j, pointwiseJetCurvature (fun k => (a (sC n) k).val) i j x =
        actualAd (U (sC n) x) (originalCurvature (normA (sC n)) i j x))) →
    Tendsto energy atTop (𝓝 energyLim) →
    (∀ᶠ n in atTop, ‖(fun i => (P₃₂ (a (sC n) i)).val)‖ + ‖a₄ (sC n)‖ ≤ CG * Real.sqrt (energy (sC n))) →
    (∀ (z : X₃), ((fun x : E4 => (P₃₂ z).val.1 x) =ᵐ[μ] fun x => z.val.1 x) ∧
      ∀ i, (fun x : E4 => (P₃₂ z).val.2 i x) =ᵐ[μ] fun x => z.val.2 i x) →
    (∀ i, (fun x : E4 => w₄ i x) =ᵐ[μ] fun x => (w i).val.1 x) →
    (∀ i, Tendsto (fun n => eLpNorm
      (fun x => (a (sC n) i).val.1 x - (w i).val.1 x) 3 μ) atTop (𝓝 0)) →
    (∀ l k (L : Lp V 2 μ →L[ℝ] ℝ),
      Tendsto (fun n => L ((P₃₂ (a (sC n) k)).val.2 l)) atTop (𝓝 (L ((w k).val.2 l)))) →
    (∀ᵐ x ∂μreg, ∀ i j, Freg x i j = pointwiseJetCurvature (fun k => (w k).val) i j x) →
    (∀ i, ContDiffOn ℝ ∞ (Breg i) Wreg) →
    (∀ x ∈ Wreg, ∀ i j, Freg x i j = originalCurvature Breg i j x) →
    (∀ y : E4, y ≠ 0 → coordinateTwoSquare (Finv y) = fInv y) →
    let Vphys := Metric.ball (0 : E4) (R * (1 / 8))
    let Vinner := Metric.ball (0 : E4) (R * (3 / 32))
    let Ainner := dilatedConnection R⁻¹ Breg
    let Finner := fun y i j => originalCurvature Ainner i j y
    let νinner := (volume : Measure E4).restrict Vinner
    let regEnergy := fun x => coordinateTwoSquare (Freg x)
    let rawEnergy := fun x => R ^ 4 * fInv (R • x)
    IntegrableOn fInv Vphys (volume : Measure E4) →
    regEnergy =ᵐ[μreg] rawEnergy ∧ Integrable regEnergy μreg ∧
    (∀ S : Set E4, (∫ x in S, regEnergy x ∂μreg) = ∫ x in S, rawEnergy x ∂μreg) ∧
    (∀ y ∈ Vinner, ∀ i j, Finner y i j = (R⁻¹)^2 • Freg (R⁻¹ • y) i j) ∧
    (fun y => coordinateTwoSquare (Finner y)) =ᵐ[νinner] fInv ∧
    Integrable (fun y => coordinateTwoSquare (Finner y)) νinner ∧
    ∀ S : Set E4, (∫ y in S, coordinateTwoSquare (Finner y) ∂νinner) =
      ∫ y in S, fInv y ∂νinner

open scoped BigOperators

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The Haar scaling in B1855 on the actual restricted ball of any radius. -/
private theorem dilation_maps_restricted_ball {t : ℝ} (ht : 0 < t) (r : ℝ) :
    Measure.map (fun x : E4 => t • x) ((volume : Measure E4).restrict (Metric.ball 0 r)) =
      ENNReal.ofReal (t ^ 4)⁻¹ • (volume : Measure E4).restrict (Metric.ball 0 (t * r)) := by
  have hDimension : Module.finrank ℝ E4 = 4 := by
    simp [E4, S4StereographicMetric.E4]
  let T : E4 → E4 := fun x => t • x
  have hT : Measurable T := (continuous_const_smul t).measurable
  have hPre : T ⁻¹' Metric.ball (0 : E4) (t * r) = Metric.ball 0 r := by
    ext x
    change (t • x ∈ Metric.ball (0 : E4) (t * r)) ↔ x ∈ Metric.ball 0 r
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_lt_mul_iff_right₀ ht
  have hMap : Measure.map T (volume : Measure E4) =
      ENNReal.ofReal (t ^ 4)⁻¹ • (volume : Measure E4) := by
    have h := Measure.map_addHaar_smul (volume : Measure E4) ht.ne'
    rw [hDimension, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ht.le 4))] at h
    exact h
  have hRestrict :
      Measure.map T ((volume : Measure E4).restrict (Metric.ball 0 r)) =
        (Measure.map T (volume : Measure E4)).restrict (Metric.ball 0 (t * r)) := by
    ext s hs
    rw [Measure.map_apply hT hs, Measure.restrict_apply (hT hs),
      Measure.restrict_apply hs, Measure.map_apply hT (hs.inter Metric.isOpen_ball.measurableSet),
      Set.preimage_inter, hPre]
  change Measure.map T _ = _
  rw [hRestrict, hMap, Measure.restrict_smul]

private theorem coordinate_energy_dilation (t : ℝ) (F : Fin 4 → Fin 4 → V) :
    coordinateTwoSquare (fun i j => t ^ 2 • F i j) = t ^ 4 * coordinateTwoSquare F := by
  have hNorm (i j : Fin 4) : ‖t ^ 2 • F i j‖ ^ 2 = t ^ 4 * ‖F i j‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg t)]
    ring
  unfold coordinateTwoSquare
  simp_rw [hNorm, ← Finset.mul_sum]
  ring

theorem the_same_infinity_filled_energy_is_its_actual_inversion_energy : ExpectedWholeB2591 := by
  intro R CG scale cut sC Ainv Finv U outside outer soft softF v X₂ X₃ P₃₂ a a₄ energy energyLim
    w w₄ Freg Breg fInv Pout Wreg μreg normA baseCurv hR hCG hsC hScale hCut hAinv hFinv hFregCont
    hOutside hRow hExterior hCurvRows hGauge hEnergy hBound hRead hW4 hStrong hWeak hFreg
    hBreg hCurvature hInvPoint Vphys Vinner Ainner Finner νinner regEnergy rawEnergy hInv
  have hCompact :=
    OriginalInfinityExteriorDataSupplyItsActualCompactEnergy.the_same_infinity_exterior_data_supply_actual_compact_energy
      R CG scale cut sC Ainv Finv U outside outer soft softF v X₂ X₃ P₃₂ a a₄ energy energyLim w w₄ Freg
      hR hCG hsC hScale hCut hAinv hFinv hFregCont hOutside hRow hExterior hCurvRows hGauge
      hEnergy hBound hRead hW4 hStrong hWeak hFreg
  obtain ⟨r, K, Ω, χ, _, _, hr, hK, hχ, _, hSew⟩ :=
    OriginalFilledBallEnergyExtendsAcrossItsActualCenter.the_same_filled_ball_energy_extends_across_its_actual_center
      (1 / 8) (by norm_num)
  have hRawInt : Integrable rawEnergy μreg := by
    have hScaled : Integrable fInv (Measure.map (fun x : E4 => R • x) μreg) := by
      change Integrable fInv (Measure.map (fun x : E4 => R • x)
        ((volume : Measure E4).restrict (Metric.ball 0 (1 / 8))))
      rw [dilation_maps_restricted_ball hR]
      exact hInv.smul_measure ENNReal.ofReal_ne_top
    have hPull := hScaled.comp_measurable (continuous_const_smul R).measurable
    exact hPull.const_mul (R ^ 4)
  have hOnCompact (n : ℕ) :
      regEnergy =ᵐ[(volume : Measure E4).restrict (K n)] rawEnergy := by
    obtain ⟨_, hKΩ, hΩ, hSmooth, hSuppCompact, hSupp, hOne⟩ := hχ n
    have hrHalf : 0 < r n / 2 := half_pos (hr n).1
    have hKReg : K n ⊆ Wreg := hKΩ.trans (hΩ.trans sdiff_subset)
    have hKLower : K n ⊆ {x : E4 | r n / 2 < ‖x‖} := by
      intro x hx
      rw [(hr n).2.2] at hx
      exact lt_of_lt_of_le (by linarith [(hr n).1]) hx.1
    have hCutSupp : tsupport (χ n) ⊆ Ball ∩ {x : E4 | r n / 2 < ‖x‖} := by
      intro x hx
      have hAnn := hSupp hx
      refine ⟨?_, hAnn.1⟩
      change x ∈ Metric.ball (0 : E4) 1
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hAnn.2]
    obtain ⟨hCompare, _, _⟩ := hCompact (r n / 2) (K n) (χ n) hrHalf
      (hK n).1 hKReg hKLower hSmooth hSuppCompact hCutSupp (fun x hx => hOne x (hKΩ hx))
    refine hCompare.trans ?_
    filter_upwards [ae_restrict_mem (hK n).1.isClosed.measurableSet] with x hx
    have hxNorm : r n / 2 < ‖x‖ := hKLower hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      have hZero : r n / 2 < 0 := by simpa only [norm_zero] using hxNorm
      exact (not_lt_of_ge hrHalf.le) hZero
    have hRx0 := smul_ne_zero hR.ne' hx0
    change coordinateTwoSquare (fun i j => R ^ 2 • Finv (R • x) i j) =
      R ^ 4 * fInv (R • x)
    rw [coordinate_energy_dilation, hInvPoint _ hRx0]
  obtain ⟨hReg, hRegInt, hRegSets⟩ := hSew regEnergy rawEnergy hRawInt hOnCompact
  have hSmall : Metric.ball (0 : E4) (3 / 32) ⊆ Wreg :=
    Metric.ball_subset_ball (by norm_num)
  have hRadius : R⁻¹ * (R * (3 / 32 : ℝ)) = 3 / 32 := by
    rw [← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]
  have hBack {y : E4} (hy : y ∈ Vinner) : R⁻¹ • y ∈ Wreg := by
    apply hSmall
    have hNorm : ‖y‖ < R * (3 / 32 : ℝ) := by
      simpa only [Vinner, Metric.mem_ball, dist_zero_right] using hy
    have hScaled := mul_lt_mul_of_pos_left hNorm (inv_pos.mpr hR)
    rw [hRadius] at hScaled
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact hScaled
  have hPhysical (y : E4) (hy : y ∈ Vinner) (i j : Fin 4) :
      Finner y i j = (R⁻¹)^2 • Freg (R⁻¹ • y) i j := by
    have hyBack := hBack hy
    change originalCurvature (dilatedConnection R⁻¹ Breg) i j y = _
    rw [OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy.the_same_connection_dilation_has_its_actual_curvature_rows
        Wreg Breg Metric.isOpen_ball hBreg R⁻¹ y hyBack i j, hCurvature _ hyBack i j]
  have hInverseMap : Measure.QuasiMeasurePreserving (fun y : E4 => R⁻¹ • y) νinner μreg := by
    refine ⟨(continuous_const_smul R⁻¹).measurable, ?_⟩
    change Measure.map (fun y : E4 => R⁻¹ • y)
      ((volume : Measure E4).restrict (Metric.ball 0 (R * (3 / 32)))) ≪ μreg
    rw [dilation_maps_restricted_ball (inv_pos.mpr hR), hRadius]
    exact Measure.smul_absolutelyContinuous.trans
      (Measure.restrict_mono hSmall (le_refl (volume : Measure E4))).absolutelyContinuous
  have hPhysicalEnergy : (fun y => coordinateTwoSquare (Finner y)) =ᵐ[νinner] fInv := by
    filter_upwards [hInverseMap.ae_eq_comp hReg, ae_restrict_mem
      (show MeasurableSet Vinner from Metric.isOpen_ball.measurableSet)] with y hEq hy
    have hEq' : regEnergy (R⁻¹ • y) = R ^ 4 * fInv y := by
      change regEnergy (R⁻¹ • y) = R ^ 4 * fInv (R • (R⁻¹ • y)) at hEq
      simpa only [smul_inv_smul₀ hR.ne'] using hEq
    have hAt : Finner y = fun i j => (R⁻¹)^2 • Freg (R⁻¹ • y) i j := by
      funext i j
      exact hPhysical y hy i j
    change coordinateTwoSquare (Finner y) = fInv y
    rw [hAt, coordinate_energy_dilation]
    change (R⁻¹)^4 * regEnergy (R⁻¹ • y) = fInv y
    rw [hEq', ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hR.ne', one_pow, one_mul]
  have hInvInner : Integrable fInv νinner :=
    hInv.mono_set (Metric.ball_subset_ball
      (mul_le_mul_of_nonneg_left (by norm_num : (3 / 32 : ℝ) ≤ 1 / 8) hR.le))
  exact ⟨hReg, hRegInt, hRegSets, hPhysical, hPhysicalEnergy,
    hInvInner.congr hPhysicalEnergy.symm,
    fun S => integral_congr_ae (ae_restrict_of_ae (s := S) hPhysicalEnergy)⟩

end KnotHolonomy.ProofExecution20261113.OriginalInfinityFilledEnergyIsItsActualInversionEnergy
