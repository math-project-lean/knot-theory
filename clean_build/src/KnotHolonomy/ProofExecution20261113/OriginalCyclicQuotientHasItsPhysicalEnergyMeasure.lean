import KnotHolonomy.ProofExecution20261113.OriginalCyclicCoverTransfersTheActualRoundCurvatureIntegral

noncomputable section
open Set MeasureTheory Function KnotHolonomy.ProofExecution20261113
open scoped BigOperators _root_.Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 8500000

namespace KnotHolonomy.ProofExecution20261113.OriginalCyclicQuotientHasItsPhysicalEnergyMeasure

private def recordBoundary (label : String) : IO Unit :=
  IO.eprintln ("B928:" ++ label ++ ":NOT_PASS")

#eval recordBoundary "ORIGINAL_CYCLIC_MAP_AND_ROUND_MEASURE_BEGIN"

theorem the_original_quotient_round_volume_integrates_its_same_exterior_energy :
let E5 := S4StereographicMetric.E5;
let S := S4StereographicMetric.S4;
letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S := S4RoundVolume.borelSpace;
let μ := S4RoundVolume.roundVolume;
let z5 := fun x : E5 => (x 3 : ℂ) + (x 4 : ℂ) * Complex.I;
let normal := fun (n : ℕ) (z : ℂ) => (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ n;
let A := {p : S | z5 p = 0};
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  ∀ q : ContinuousMap S S,
    (∀ p : S, (q p : E5) 0 = (p : E5) 0 ∧ (q p : E5) 1 = (p : E5) 1 ∧
      (q p : E5) 2 = (p : E5) 2 ∧ z5 (q p) = normal ν (z5 p)) →
    ∀ (up down : S → ℂ) (energyUp : S → ℝ),
      Integrable down μ → Integrable energyUp μ →
      (∀ p, 0 ≤ energyUp p ∧ up p = ((2 * energyUp p : ℝ) : ℂ)) →
      (∀ p ∈ Aᶜ, up p = (ν : ℂ) * down (q p)) →
      (∀ p ∈ A, down p = 0) →
      let quotientVolume := (ν : ℝ≥0∞)⁻¹ • Measure.map q μ;
      let energyDown := fun p : S => ((ν : ℝ) / 2) * (down p).re;
      Surjective q ∧ μ A = 0 ∧ MeasurePreserving q μ μ ∧
      quotientVolume = (ν : ℝ≥0∞)⁻¹ • μ ∧ quotientVolume A = 0 ∧
      Integrable energyDown quotientVolume ∧
      (∀ p, 0 ≤ energyDown p) ∧
      (∀ p ∈ Aᶜ, energyDown (q p) = energyUp p) ∧
      (∫ p, energyDown p ∂quotientVolume) = (∫ p, energyUp p ∂μ) / (ν : ℝ) ∧
      ((∫ p, energyDown p ∂quotientVolume) = 0 ↔ (∫ p, energyUp p ∂μ) = 0)
:= by
  intro E5 S
  let _ : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace
  let _ : BorelSpace S := S4RoundVolume.borelSpace
  intro μ z5 normal A ν ell hPos hLt q hCoord up down energyUp hDown _hUpInt
    hUp hPull hZero quotientVolume energyDown
  obtain ⟨q₀, _, hSurj, hFixed, hCoord₀, _, hAxis, hPres, _⟩ :=
    OriginalCyclicCoverTransfersTheActualRoundCurvatureIntegral.the_original_cyclic_cover_transfers_its_actual_round_curvature_integral
      ν ell hPos hLt
  have hSameMap : q = q₀ := by
    apply ContinuousMap.ext
    intro p
    apply Subtype.ext
    apply PiLp.ext
    intro i
    obtain ⟨hq0, hq1, hq2, hqz⟩ := hCoord p
    obtain ⟨hr0, hr1, hr2, hrz⟩ := hCoord₀ p
    have hZ : z5 (q p) = z5 (q₀ p) := hqz.trans hrz.symm
    have h3 : (q p : E5) 3 = (q₀ p : E5) 3 := by
      simpa [z5, Complex.mul_re] using congrArg Complex.re hZ
    have h4 : (q p : E5) 4 = (q₀ p : E5) 4 := by
      simpa [z5, Complex.mul_im] using congrArg Complex.im hZ
    fin_cases i
    · exact hq0.trans hr0.symm
    · exact hq1.trans hr1.symm
    · exact hq2.trans hr2.symm
    · exact h3
    · exact h4
  subst q₀
  have hν : 0 < ν := lt_trans hPos hLt
  have hνr : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν
  have hVolume : quotientVolume = (ν : ℝ≥0∞)⁻¹ • μ := by
    dsimp only [quotientVolume]
    rw [hPres.map_eq]
  have hVolumeZero : quotientVolume A = 0 := by
    rw [hVolume, Measure.smul_apply, hAxis]
    simp
  have hSameEnergy (p : S) (hp : p ∈ Aᶜ) : energyDown (q p) = energyUp p := by
    have hComplex : ((2 * energyUp p : ℝ) : ℂ) = (ν : ℂ) * down (q p) :=
      (hUp p).2.symm.trans (hPull p hp)
    have hReal : 2 * energyUp p = (ν : ℝ) * (down (q p)).re := by
      simpa [Complex.mul_re] using congrArg Complex.re hComplex
    dsimp only [energyDown]
    linarith
  have hNonnegative (y : S) : 0 ≤ energyDown y := by
    obtain ⟨p, rfl⟩ := hSurj y
    by_cases hp : p ∈ A
    · rw [hFixed p hp]
      simp [energyDown, hZero p hp]
    · rw [hSameEnergy p hp]
      exact (hUp p).1
  have hIntegrableRound : Integrable energyDown μ :=
    hDown.re.const_mul ((ν : ℝ) / 2)
  have hνe : (ν : ℝ≥0∞) ≠ 0 := by exact_mod_cast hν.ne'
  have hIntegrableQuotient : Integrable energyDown quotientVolume := by
    rw [hVolume]
    exact hIntegrableRound.smul_measure (ENNReal.inv_ne_top.mpr hνe)
  have hOnMap : AEStronglyMeasurable energyDown (Measure.map q μ) := by
    rw [hPres.map_eq]
    exact hIntegrableRound.aestronglyMeasurable
  have hOutside : ∀ᵐ p ∂μ, p ∈ Aᶜ := ae_iff.mpr (by simpa using hAxis)
  have hAe : (fun p => energyDown (q p)) =ᵐ[μ] energyUp := by
    filter_upwards [hOutside] with p hp
    exact hSameEnergy p hp
  have hIntegral : (∫ p, energyDown p ∂quotientVolume) = (∫ p, energyUp p ∂μ) / (ν : ℝ) := by
    dsimp only [quotientVolume]
    rw [integral_smul_measure, integral_map hPres.measurable.aemeasurable hOnMap, integral_congr_ae hAe]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul]
  refine ⟨hSurj, hAxis, hPres, hVolume, hVolumeZero, hIntegrableQuotient, hNonnegative,
    hSameEnergy, hIntegral, ?_⟩
  rw [hIntegral, div_eq_iff hνr.ne', zero_mul]

#eval recordBoundary "SAME_QUOTIENT_INTEGRAL_AND_VANISHING_END"

end KnotHolonomy.ProofExecution20261113.OriginalCyclicQuotientHasItsPhysicalEnergyMeasure

#eval IO.eprintln "B928:SOURCE_EOF:NOT_PASS"

