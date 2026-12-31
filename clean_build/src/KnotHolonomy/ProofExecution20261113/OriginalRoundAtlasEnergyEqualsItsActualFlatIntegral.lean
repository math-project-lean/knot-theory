import KnotHolonomy.ProofExecution20261113.OriginalNativeSphereCurvatureHasItsSamePhysicalEnergy
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms

noncomputable section

open Set MeasureTheory
open scoped _root_.Topology ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalRoundAtlasEnergyEqualsItsActualFlatIntegral

open S4StereographicMetric (S4 E4 sphereMap conformalDensity)
open S4StereographicTransitionPositive (transition)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V coordinateTwoSquare)
open scoped S4RoundVolume

def ExpectedWholeB2592 : Prop :=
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

end KnotHolonomy.ProofExecution20261113.OriginalRoundAtlasEnergyEqualsItsActualFlatIntegral

namespace KnotHolonomy.ProofExecution20261113.OriginalRoundAtlasEnergyEqualsItsActualFlatIntegral

open S4StereographicMetric (S4 E4 sphereMap conformalDensity sphereMap_smooth)
open S4StereographicTransitionPositive (transition actual_chart_transition)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open scoped S4RoundVolume

private theorem integral_in_actual_chart (energy : S4 → ℝ)
    (hEnergy : Integrable energy S4RoundVolume.roundVolume) (c : Bool)
    (B : Set S4) (hB : MeasurableSet B) :
    (∫ p in B, energy p ∂S4RoundVolume.roundVolume) =
      ∫ x in sphereMap c ⁻¹' B, energy (sphereMap c x) * conformalDensity x
        ∂(volume : Measure E4) := by
  have hPre : MeasurableSet (sphereMap c ⁻¹' B) :=
    (sphereMap_smooth c 0).continuous.measurable hB
  have hTransport :=
    OriginalNativeSphereCurvatureHasItsSamePhysicalEnergy.the_same_outward_round_density_transports_its_actual_integral_in_both_charts
      (B.indicator energy) (hEnergy.indicator hB) c
  rw [← integral_indicator hB, hTransport.2, ← integral_indicator hPre]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    by_cases hx : sphereMap c x ∈ B <;> simp [hx]

private theorem sphere_map_false_injective : Function.Injective (sphereMap false) := by
  rw [← actual_chart_transition.1]
  exact (show Function.LeftInverse RoundS4CyclicGeometry.chartZeroOPH
    RoundS4CyclicGeometry.chartZero from RoundS4CyclicGeometry.chartZero_inverse).injective

private theorem sphere_map_true_injective : Function.Injective (sphereMap true) := by
  rw [← actual_chart_transition.2.1]
  exact (show Function.LeftInverse RoundS4CyclicGeometry.chartInfinityOPH
    RoundS4CyclicGeometry.chartInfinity from RoundS4CyclicGeometry.chartInfinity_inverse).injective

private theorem sphere_map_true_at_nonzero (x : E4) (hx : x ≠ 0) :
    sphereMap true x = sphereMap false (transition x) := by
  have hTransition := actual_chart_transition.2.2.2 x hx
  calc
    sphereMap true x = RoundS4CyclicGeometry.chartInfinity x :=
      (congrFun actual_chart_transition.2.1 x).symm
    _ = RoundS4CyclicGeometry.chartInfinity (transition (transition x)) :=
      congrArg RoundS4CyclicGeometry.chartInfinity hTransition.2.2.2.symm
    _ = RoundS4CyclicGeometry.chartZero (transition x) :=
      RoundS4CyclicGeometry.chart_overlap (transition x) hTransition.2.2.1
    _ = sphereMap false (transition x) := congrFun actual_chart_transition.1 (transition x)

set_option maxHeartbeats 1500000 in
theorem the_same_round_atlas_energy_equals_its_actual_flat_integral :
    ExpectedWholeB2592 := by
  intro R b fEnergy up Frad Finner μ Wout Win Out Inn Q Qstar fInv energyUp
    hR hOut hCover hFlat hUp hFrad hOuterDensity hInnerDensity hInnerAE hJacobian
  have hOutMeas : MeasurableSet Out := hOut.measurableSet
  have hWoutMeas : MeasurableSet Wout := Metric.isOpen_ball.measurableSet
  have hQMeas : MeasurableSet Q :=
    (sphereMap_smooth true 0).continuous.measurable hOutMeas.compl
  have hQsub : Q ⊆ Win := by
    intro x hx
    have hNotOut : sphereMap true x ∉ Out := hx
    have hm : sphereMap true x ∈ Out ∪ Inn := by
      rw [hCover]
      exact mem_univ _
    rcases hm with hp | ⟨y, hy, heq⟩
    · exact (hNotOut hp).elim
    · exact sphere_map_true_injective heq ▸ hy
  have hOuterPre : sphereMap false ⁻¹' Out = Wout :=
    preimage_image_eq Wout sphere_map_false_injective
  have hImage : transition '' Qstar = Woutᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx0 : x ≠ 0 := fun hz => hx.2 (mem_singleton_iff.mpr hz)
      intro hy
      have hNotOut : sphereMap true x ∉ Out := hx.1
      apply hNotOut
      rw [sphere_map_true_at_nonzero x hx0]
      exact ⟨transition x, hy, rfl⟩
    · intro hy
      have hy0 : y ≠ 0 := by
        intro hZero
        apply hy
        rw [hZero]
        exact Metric.mem_ball_self (div_pos (by norm_num) hR)
      have hTransition := actual_chart_transition.2.2.2 y hy0
      have ht0 : transition y ≠ 0 := hTransition.2.2.1
      refine ⟨transition y, ⟨?_, fun hz => ht0 (mem_singleton_iff.mp hz)⟩,
        hTransition.2.2.2⟩
      intro hInOut
      obtain ⟨z, hz, hzeq⟩ := hInOut
      have hPoint : sphereMap false z = sphereMap false y :=
        hzeq.trans ((sphere_map_true_at_nonzero (transition y) ht0).trans
          (congrArg (sphereMap false) hTransition.2.2.2))
      exact hy (sphere_map_false_injective hPoint ▸ hz)
  have hEnergy : Integrable energyUp μ := hUp.re.div_const 2
  have hOuter :
      (∫ p in Out, energyUp p ∂μ) =
        ∫ x in Wout, fEnergy (x - b) ∂(volume : Measure E4) := by
    calc
      (∫ p in Out, energyUp p ∂μ) =
          ∫ x in sphereMap false ⁻¹' Out, energyUp (sphereMap false x) * conformalDensity x
            ∂(volume : Measure E4) :=
        integral_in_actual_chart energyUp hEnergy false Out hOutMeas
      _ = ∫ x in Wout, energyUp (sphereMap false x) * conformalDensity x
            ∂(volume : Measure E4) := by rw [hOuterPre]
      _ = ∫ x in Wout, fEnergy (x - b) ∂(volume : Measure E4) :=
        setIntegral_congr_fun hWoutMeas fun x hx => (hOuterDensity x hx).trans (hFrad x hx)
  have hQstarMeas : MeasurableSet Qstar := hQMeas.diff (measurableSet_singleton _)
  have hQstarNZ : Qstar ⊆ {x : E4 | x ≠ 0} :=
    fun _ hx hz => hx.2 (mem_singleton_iff.mpr hz)
  have hNull : (volume : Measure E4) ({0} : Set E4) = 0 := measure_singleton _
  have hQstarAE : Qstar =ᵐ[(volume : Measure E4)] Q :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hNull)
  have hQstarVolume : (volume : Measure E4).restrict Qstar = (volume : Measure E4).restrict Q :=
    Measure.restrict_congr_set hQstarAE
  have hInner :
      (∫ p in Outᶜ, energyUp p ∂μ) =
        ∫ x in Woutᶜ, fEnergy (x - b) ∂(volume : Measure E4) := by
    calc
      (∫ p in Outᶜ, energyUp p ∂μ) =
          ∫ x in Q, energyUp (sphereMap true x) * conformalDensity x ∂(volume : Measure E4) :=
        integral_in_actual_chart energyUp hEnergy true Outᶜ hOutMeas.compl
      _ = ∫ x in Q, coordinateTwoSquare (Finner x) ∂(volume : Measure E4) :=
        setIntegral_congr_fun hQMeas fun x hx => hInnerDensity x (hQsub hx)
      _ = ∫ x in Q, fInv x ∂(volume : Measure E4) :=
        integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hQsub hInnerAE)
      _ = ∫ x in Qstar, fInv x ∂(volume : Measure E4) := by rw [hQstarVolume]
      _ = ∫ x in transition '' Qstar, fEnergy (x - b) ∂(volume : Measure E4) :=
        (hJacobian Qstar hQstarMeas hQstarNZ).2
      _ = ∫ x in Woutᶜ, fEnergy (x - b) ∂(volume : Measure E4) := by rw [hImage]
  have hFlatShift : Integrable (fun x : E4 => fEnergy (x - b)) (volume : Measure E4) := by
    simpa only [sub_eq_add_neg] using hFlat.comp_add_right (-b)
  refine ⟨hQMeas, hQsub, hImage, hEnergy, hOuter, hInner, ?_⟩
  calc
    (∫ p, energyUp p ∂μ) = (∫ p in Out, energyUp p ∂μ) + ∫ p in Outᶜ, energyUp p ∂μ :=
      (integral_add_compl hOutMeas hEnergy).symm
    _ = (∫ x in Wout, fEnergy (x - b) ∂(volume : Measure E4)) +
        ∫ x in Woutᶜ, fEnergy (x - b) ∂(volume : Measure E4) := by rw [hOuter, hInner]
    _ = ∫ x, fEnergy (x - b) ∂(volume : Measure E4) :=
      integral_add_compl hWoutMeas hFlatShift
    _ = ∫ x, fEnergy x ∂(volume : Measure E4) := by
      simpa only [sub_eq_add_neg] using
        integral_add_right_eq_self (μ := (volume : Measure E4)) fEnergy (-b)

end KnotHolonomy.ProofExecution20261113.OriginalRoundAtlasEnergyEqualsItsActualFlatIntegral

