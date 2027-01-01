import P036OriginalStageEnergyMeasure
import P036OriginalStageOrdinaryJets
import P036OriginalMetricJetBudget

/-! Produced compact-chart bounds in the SAME original global finite
Sobolev norm. Original normalized chart measure, original reference and
Levi-Civita jets, and original E03/E12 coefficient slots are all retained. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace KnotHolonomy.P036OriginalStageEnergyBound
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeCompactTestStages NativeSobolevCompletion NativeCompactMultipliers
open KnotHolonomy.P036OriginalTargetSpace
open KnotHolonomy.P036OriginalCompactChartMeasure
open KnotHolonomy.P036OriginalStageEnergyMeasure
open KnotHolonomy.P036OriginalStageOrdinaryJets
open KnotHolonomy.P036OriginalCovariantCoefficientBound
open KnotHolonomy.P036OriginalMetricJetBudget
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace
  KnotHolonomy.P002I02.originalComplementMeasurableSpace
  KnotHolonomy.P002I02.originalComplementBorelSpace
variable {q : ℕ}
variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) q)
variable (i : OriginalNativeChart S) (Q : Set (NativeE 4))
  (hQ : IsCompact Q) (hQU : Q ⊆ (originalNativeAtlas S).domain i) (m : ℕ)

/-- No chart norm equivalence is assumed. The fixed finite constant is
constructed from the original compact covariant expansion and the actual
normal/regular chart measure upper bound. -/
theorem stageInner_le_coefficientEnergy :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : nativeChartStage R.toNativeLinearTransport i Q,
      (orderedForm S hS m q R).inner s.val s.val ≤
        C * coefficientEnergy S R i Q hQ hQU m s := by
  obtain ⟨D⟩ := exists_compactChartMeasure S hS i Q hQ hQU
  obtain ⟨B,hB,hbound⟩ := finiteJetPairing_le_squareBudget S hS i q R m
    D.carrier D.compact D.domain_subset
  refine ⟨D.upper.toReal * B,mul_nonneg ENNReal.toReal_nonneg hB.le,?_⟩
  intro s
  let F : NativeE 4 → ℝ := ordinarySquareBudget S hS i q R m s.val
  have hF : Integrable F volume := ordinarySquareBudget_integrable S R i Q hQ hQU m hS s
  have hF0 (x : NativeE 4) : 0 ≤ F x := ordinarySquareBudget_nonneg S hS i q R m s.val x
  have hBF : Integrable (fun x => B * F x) (D.upper • volume.restrict D.carrier) :=
    ((hF.const_mul B).restrict).smul_measure D.upper_ne_top
  have hBFnu : Integrable (fun x => B * F x) D.measure := hBF.mono_measure D.domination
  have henergy0 : ∀ᵐ x ∂D.measure,
      0 ≤ nativeJetPairing (originalNativeConnection S hS) (originalNativeMetric S hS)
        s.val s.val m i x := by
    filter_upwards [D.ae_mem] with x hx
    rw [← (pairingField_spec S hS R m s.val s.val).2.2.2 i x (D.domain_subset hx)]
    exact pairingField_nonneg S hS R m s.val _
  have henergy : ∀ᵐ x ∂D.measure,
      nativeJetPairing (originalNativeConnection S hS) (originalNativeMetric S hS)
        s.val s.val m i x ≤ B * F x :=
    D.ae_mem.mono (fun x hx => hbound s.val x hx)
  have hrestricted : (∫ x in D.carrier, F x) ≤ ∫ x, F x :=
    integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hF0) hF
  calc
    (orderedForm S hS m q R).inner s.val s.val =
        ∫ x, nativeJetPairing (originalNativeConnection S hS) (originalNativeMetric S hS)
          s.val s.val m i x ∂D.measure :=
      stageInner_eq_chartIntegral S hS R i Q hQ hQU s m D
    _ ≤ ∫ x, B * F x ∂D.measure := integral_mono_of_nonneg henergy0 hBFnu henergy
    _ ≤ ∫ x, B * F x ∂(D.upper • volume.restrict D.carrier) :=
      integral_mono_measure D.domination
        (Eventually.of_forall (fun x => mul_nonneg hB.le (hF0 x))) hBF
    _ = (D.upper.toReal * B) * ∫ x in D.carrier, F x := by
      rw [integral_smul_measure, integral_const_mul]
      change D.upper.toReal * (B * _) = _
      ring
    _ ≤ (D.upper.toReal * B) * ∫ x, F x :=
      mul_le_mul_of_nonneg_left hrestricted (mul_nonneg ENNReal.toReal_nonneg hB.le)
    _ = _ := by rw [ordinarySquareBudget_integral S R i Q hQ hQU m hS s]

/-- All ordinary E03/E12 coefficient jets tending to zero on a common
compact stage force the entire original global covariant H^m energy
to zero. This is a proved implication with a produced constant. -/
theorem stageInner_tendsto_zero
    (s : ℕ → nativeChartStage R.toNativeLinearTransport i Q)
    (hs : ∀ a : Fin q → Fin 4,
      Tendsto (fun j => (coefficientCore S R i Q hQ hQU m (s j) a :
        SchwartzGraphCompletion 4 3 m)) atTop (𝓝 0)) :
    Tendsto (fun j => (orderedForm S hS m q R).inner (s j).val (s j).val) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := stageInner_le_coefficientEnergy S hS R i Q hQ hQU m
  have hupper := (coefficientEnergy_tendsto_zero S R i Q hQ hQU m s hs).const_mul C
  have hupper0 : Tendsto (fun j => C * coefficientEnergy S R i Q hQ hQU m (s j))
      atTop (𝓝 0) := by simpa only [mul_zero] using hupper
  apply squeeze_zero _ (fun j => hbound (s j)) hupper0
  intro j
  change 0 ≤ ∫ p, pairingField S hS m (s j).val (s j).val p ∂originalFullMeasure S
  exact integral_nonneg (pairingField_nonneg S hS R m (s j).val)

theorem stageInsertion_tendsto_zero
    (s : ℕ → nativeChartStage R.toNativeLinearTransport i Q)
    (hs : ∀ a : Fin q → Fin 4,
      Tendsto (fun j => (coefficientCore S R i Q hQ hQU m (s j) a :
        SchwartzGraphCompletion 4 3 m)) atTop (𝓝 0)) :
    Tendsto (fun j => coreInsertion (orderedForm S hS m q R) (s j).val) atTop (𝓝 0) := by
  have henergy := stageInner_tendsto_zero S hS R i Q hQ hQU m s hs
  have hsq : Tendsto (fun j => ‖coreInsertion (orderedForm S hS m q R) (s j).val‖^2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [coreInsertion_norm_sq] using henergy
  have hnorm := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, sub_zero, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hnorm

#print axioms stageInner_le_coefficientEnergy
#print axioms stageInner_tendsto_zero
#print axioms stageInsertion_tendsto_zero
end KnotHolonomy.P036OriginalStageEnergyBound

