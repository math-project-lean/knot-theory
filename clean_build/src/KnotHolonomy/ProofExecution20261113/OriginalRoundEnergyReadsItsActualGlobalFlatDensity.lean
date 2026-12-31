import KnotHolonomy.ProofExecution20261113.OriginalRoundAtlasEnergyEqualsItsActualFlatIntegral

noncomputable section

open Set MeasureTheory
open scoped _root_.Topology ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalRoundEnergyReadsItsActualGlobalFlatDensity

open S4StereographicMetric (S4 E4 sphereMap conformalDensity)
open S4StereographicTransitionPositive (transition)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V coordinateTwoSquare)
open scoped S4RoundVolume

def ExpectedWholeB2597 : Prop :=
  ∀ (R : ℝ) (b : E4) (fEnergy : E4 → ℝ)
    (up : S4 → ℂ) (Frad Finner : E4 → Fin 4 → Fin 4 → V),
    let μ := S4RoundVolume.roundVolume
    let Wout := Metric.ball (0 : E4) (32 / R)
    let Win := Metric.ball (0 : E4) (R * (3 / 32))
    let Out := sphereMap false '' Wout
    let Inn := sphereMap true '' Win
    let Q := sphereMap true ⁻¹' Outᶜ
    let Qstar := Q \ {(0 : E4)}
    let fInv := fun x : E4 => ((‖x‖ ^ 2)⁻¹) ^ 4 * fEnergy (transition x - b)
    let energyUp := fun p : S4 => (up p).re / 2
    0 < R → IsOpen Out → Out ∪ Inn = (univ : Set S4) →
    Integrable fEnergy (volume : Measure E4) → Integrable up μ →
    (∀ x ∈ Wout, coordinateTwoSquare (Frad x) = fEnergy (x - b)) →
    (∀ x ∈ Wout, energyUp (sphereMap false x) * conformalDensity x =
      coordinateTwoSquare (Frad x)) →
    (∀ x ∈ Win, energyUp (sphereMap true x) * conformalDensity x =
      coordinateTwoSquare (Finner x)) →
    ((fun x => coordinateTwoSquare (Finner x)) =ᵐ[(volume : Measure E4).restrict Win] fInv) →
    (∀ P : Set E4, MeasurableSet P → P ⊆ {x : E4 | x ≠ 0} →
      IntegrableOn fInv P (volume : Measure E4) ∧
      (∫ x in P, fInv x ∂(volume : Measure E4)) =
        ∫ y in transition '' P, fEnergy (y - b) ∂(volume : Measure E4)) →
    MeasurableSet Q ∧ Q ⊆ Win ∧ transition '' Qstar = Woutᶜ ∧
    Integrable energyUp μ ∧
    (∫ p in Out, energyUp p ∂μ) = (∫ x in Wout, fEnergy (x - b) ∂(volume : Measure E4)) ∧
    (∫ p in Outᶜ, energyUp p ∂μ) = (∫ x in Woutᶜ, fEnergy (x - b) ∂(volume : Measure E4)) ∧
    (∫ p, energyUp p ∂μ) = ∫ x, fEnergy x ∂(volume : Measure E4)
    ∧ let chartEnergy := fun x : E4 => energyUp (sphereMap false x) * conformalDensity x
      chartEnergy =ᵐ[(volume : Measure E4)] (fun x => fEnergy (x - b)) ∧
      Integrable chartEnergy (volume : Measure E4) ∧
      ∀ S : Set E4, (∫ x in S, chartEnergy x ∂(volume : Measure E4)) =
        ∫ x in S, fEnergy (x - b) ∂(volume : Measure E4)


open S4StereographicTransitionPositive (actual_chart_transition)
open private transition_measurable transition_preserves_weighted transition_density transition_det from
  KnotHolonomy.ProofExecution20261113.S4RoundVolume
open private sphere_map_true_at_nonzero from
  KnotHolonomy.ProofExecution20261113.OriginalRoundAtlasEnergyEqualsItsActualFlatIntegral

private theorem conformal_density_pos (x : E4) : 0 < conformalDensity x :=
  pow_pos (S4StereographicMetric.conformalFactor_positive x) 4

private theorem ae_transition_from_original_volume {P : E4 → Prop}
    (hP : ∀ᵐ x ∂(volume : Measure E4), P x) :
    ∀ᵐ y ∂(volume : Measure E4), P (transition y) := by
  have hWeighted : ∀ᵐ x ∂S4RoundVolume.weighted, P x :=
    (ae_withDensity_iff S4RoundVolume.density_measurable).mpr (hP.mono fun _ hx _ => hx)
  have hPres : MeasurePreserving transition S4RoundVolume.weighted S4RoundVolume.weighted :=
    ⟨transition_measurable, transition_preserves_weighted⟩
  have hPulled : ∀ᵐ y ∂S4RoundVolume.weighted, P (transition y) :=
    hPres.quasiMeasurePreserving.ae hWeighted
  apply ((ae_withDensity_iff S4RoundVolume.density_measurable).mp hPulled).mono
  intro y hy
  exact hy (ne_of_gt (ENNReal.ofReal_pos.mpr (conformal_density_pos y)))

private theorem conformal_density_transition_factor (x : E4) (hx : x ≠ 0) :
    conformalDensity x = ((‖x‖ ^ 2)⁻¹) ^ 4 * conformalDensity (transition x) := by
  have hScale : 0 ≤ (‖x‖ ^ 8)⁻¹ := inv_nonneg.mpr (pow_nonneg (norm_nonneg x) 8)
  have hDensity := transition_density x hx
  rw [transition_det x hx] at hDensity
  change ENNReal.ofReal ((‖x‖ ^ 8)⁻¹) * ENNReal.ofReal (conformalDensity (transition x)) =
    ENNReal.ofReal (conformalDensity x) at hDensity
  rw [← ENNReal.ofReal_mul hScale] at hDensity
  have hReal := congrArg ENNReal.toReal hDensity
  rw [inv_pow, ← pow_mul]
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hScale (conformal_density_pos (transition x)).le),
    ENNReal.toReal_ofReal (conformal_density_pos x).le] using hReal.symm

/-- The original round energy density has the original global translated
flat readout in the outer chart. -/
theorem the_same_round_energy_reads_its_actual_global_flat_density :
    ExpectedWholeB2597 := by
  intro R b fEnergy up Frad Finner μ Wout Win Out Inn Q Qstar fInv energyUp
    hR hOut hCover hFlat hUp hFrad hOuterDensity hInnerDensity hInnerAE hJacobian
  obtain ⟨hQMeas, hQsub, hImage, hEnergy, hOutIntegral, hInIntegral, hTotal⟩ :=
    OriginalRoundAtlasEnergyEqualsItsActualFlatIntegral.the_same_round_atlas_energy_equals_its_actual_flat_integral
      R b fEnergy up Frad Finner hR hOut hCover hFlat hUp hFrad hOuterDensity hInnerDensity
      hInnerAE hJacobian
  let chartEnergy := fun y : E4 => energyUp (sphereMap false y) * conformalDensity y
  have hChartAE : chartEnergy =ᵐ[(volume : Measure E4)] (fun y => fEnergy (y - b)) := by
    have hInnerImp : ∀ᵐ x ∂(volume : Measure E4),
        x ∈ Win → coordinateTwoSquare (Finner x) = fInv x :=
      ae_imp_of_ae_restrict hInnerAE
    filter_upwards [ae_transition_from_original_volume hInnerImp] with y hyAE
    by_cases hy : y ∈ Wout
    · exact (hOuterDensity y hy).trans (hFrad y hy)
    · have hy0 : y ≠ 0 := by
        intro hZero
        apply hy
        rw [hZero]
        exact Metric.mem_ball_self (div_pos (by norm_num) hR)
      have hTransition := actual_chart_transition.2.2.2 y hy0
      have hInv := hTransition.2.2.2
      have hx0 := hTransition.2.2.1
      have hyImage : y ∈ transition '' Qstar := by
        rw [hImage]
        exact hy
      have hxWin : transition y ∈ Win := by
        obtain ⟨x, hx, rfl⟩ := hyImage
        have hxNonzero : x ≠ 0 := fun hz => hx.2 (mem_singleton_iff.mpr hz)
        rw [(actual_chart_transition.2.2.2 x hxNonzero).2.2.2]
        exact hQsub hx.1
      have hSphere : sphereMap true (transition y) = sphereMap false y :=
        (sphere_map_true_at_nonzero (transition y) hx0).trans (congrArg (sphereMap false) hInv)
      have hDensity := conformal_density_transition_factor (transition y) hx0
      rw [hInv] at hDensity
      have hRead := (hInnerDensity (transition y) hxWin).trans (hyAE hxWin)
      change energyUp (sphereMap true (transition y)) * conformalDensity (transition y) =
        ((‖transition y‖ ^ 2)⁻¹) ^ 4 * fEnergy (transition (transition y) - b) at hRead
      rw [hInv, hSphere, hDensity, mul_left_comm] at hRead
      have hScale : ((‖transition y‖ ^ 2)⁻¹) ^ 4 ≠ 0 :=
        pow_ne_zero 4 (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0)))
      exact mul_left_cancel₀ hScale hRead
  have hShift : Integrable (fun y : E4 => fEnergy (y - b)) (volume : Measure E4) := by
    simpa only [sub_eq_add_neg] using hFlat.comp_add_right (-b)
  refine ⟨hQMeas, hQsub, hImage, hEnergy, hOutIntegral, hInIntegral, hTotal,
    hChartAE, hShift.congr hChartAE.symm, ?_⟩
  intro S
  exact integral_congr_ae hChartAE.restrict

end KnotHolonomy.ProofExecution20261113.OriginalRoundEnergyReadsItsActualGlobalFlatDensity
