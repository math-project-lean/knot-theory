import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothCoefficientSequenceApproximatesBothFourthPowerDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalTheCoupledDeletedAxisRowHasThreeJetsWithNoForcingAssumption

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators Pointwise InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (flatPrincipal)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball μ)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalOneSmoothCoefficientSequenceApproximatesBothFourthPowerDerivatives
open OriginalTheCoupledDeletedAxisRowHasThreeJetsWithNoForcingAssumption

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundedWeakCoefficientRowsSupplyAllThreeActualCoupledCuts

private lemma bounded_coefficient_mem_six {U : Set E4} (hU : IsOpen U) (hUB : U ⊆ Ball)
    {H : E4 → C4 →L[ℂ] C4} (hc : Continuous H) {D : ℝ} (hb : ∀ x ∈ U, ‖H x‖ ≤ D) :
    MemLp H 6 (volume.restrict U) := by
  let _ : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let _ : IsFiniteMeasure ((volume : Measure E4).restrict U) :=
    ⟨(Measure.restrict_mono hUB le_rfl Set.univ).trans_lt (measure_lt_top μ _)⟩
  exact MemLp.of_bound hc.aestronglyMeasurable D
    (ae_restrict_of_forall_mem hU.measurableSet hb)

theorem bounded_weak_coefficient_rows_supply_all_three_actual_coupled_cuts :
∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (U : Set E4) (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (coord : (Fin 2 × Fin 2) ≃ Fin 4) (σ : Fin 4 → ℝ)
    (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
    (x₀ : E4), x₀ ∈ U → IsOpen U → U ⊆ Ball → (∀ i, ContDiff ℝ ∞ (A i)) →
    (∀ i, |σ i| = 1) →
    (∀ j x, x ∈ U → ∀ (u : C4) (s : Fin 2 × Fin 2),
      A j x u s = ∑ i : Fin 2 × Fin 2,
        (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
          a (coord s) j (coord i) x) • u i) →
    (∀ k j i, ContinuousAt (a k j i) x₀) →
    (∀ k j i, a k j i x₀ = 0) →
    ∀ R : ℝ, 0 < R →
    Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    ∃ r : ℝ, 0 < r ∧ 8 * r < R ∧
    Metric.closedBall x₀ (8 * r) ⊆ U ∧
    ∃ θ : E4 → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    EqOn θ 1 (Metric.closedBall x₀ r) ∧
    tsupport θ ⊆ Metric.ball x₀ (2 * r) ∧
    ∃ K : Set E4, IsCompact K ∧ K ⊆ Metric.ball x₀ R ∧
    K ⊆ Metric.closedBall x₀ (8 * r) ∧
    ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (H : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (G : Fin 4 → Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4),
    (∀ l s, Continuous (H l s)) →
    (∀ l s j, MemLp (G l s j) 4 volume) → (∀ l s j k, MemLp (T l s j k) 4 volume) →
    (∀ l s j, weakSixLocalDirection U (H l s) (G l s j) j) →
    (∀ l s j k, weakSixLocalDirection U (G l s j) (T l s j k) k) →
    (∀ l s j, (eLpNorm (G l s j) 4 volume).toReal ≤ D) →
    (∀ l s j k, (eLpNorm (T l s j k) 4 volume).toReal ≤ D) →
    (∀ l s x, x ∈ U → ‖H l s x‖ ≤ D) →
    ∀ v : Fin 4 → E4 → C4, (∀ s, MemLp (v s) 2 (volume.restrict U)) →
    let f := fun (l : Fin 4) (x : E4) => ∑ s : Fin 4, H l s x (v s x)
    let E := ∑ s : Fin 4, (eLpNorm (v s) 2 (volume.restrict U)).toReal
    (∀ (l : Fin 4) (φ : E4 → C4), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U \ Z →
      let adj := fun x : E4 =>
        -(∑ i : Fin 4, fderiv ℝ (fun y => (A i y).adjoint (φ y)) x
          (S4StereographicMetric.basis i)) + (0 : C4 →L[ℂ] C4).adjoint (φ x)
      Integrable (fun x => inner ℂ (φ x) (f l x)) ∧
      Integrable (fun x => inner ℂ (adj x) (v l x)) ∧
      (∫ x, inner ℂ (φ x) (f l x)) = ∫ x, inner ℂ (adj x) (v l x)) →
    let w₂ := fun (l : Fin 4) (x : E4) => θ x • v l x
    (∀ l, Function.support (w₂ l) ⊆ K ∧ MemLp (w₂ l) 2 volume ∧
      (eLpNorm (w₂ l) 2 volume).toReal ≤ C * E) ∧
  ∃ (U₁ : Fin 4 → Fin 4 → E4 → C4) (D₂ : Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
    (∀ l j, Function.support (U₁ l j) ⊆ K ∧ MemLp (U₁ l j) 2 volume ∧
      firstWeakJet (w₂ l) (U₁ l j) j ∧ (eLpNorm (U₁ l j) 2 volume).toReal ≤ C * E) ∧
    (∀ l j k, Function.support (D₂ l j k) ⊆ K ∧ MemLp (D₂ l j k) 2 volume ∧
      firstWeakJet (U₁ l j) (D₂ l j k) k ∧ (eLpNorm (D₂ l j k) 2 volume).toReal ≤ C * E) ∧
    ∀ l j k i, Function.support (Q l j k i) ⊆ K ∧ MemLp (Q l j k i) 2 volume ∧
      firstWeakJet (D₂ l j k) (Q l j k i) i ∧
      (eLpNorm (Q l j k i) 2 volume).toReal ≤ C * E := by
  intro split normal Z U A coord σ a x₀ hx hU hUB hA hσ hrow ha hz R hR hbox
  obtain ⟨r, hr, hrR, hsub, θ, hθ, hθc, hθone, hθs, K, hK, hKR, hK8, cuts⟩ :=
    the_coupled_deleted_axis_row_has_three_jets_with_no_forcing_assumption
      split U A coord σ a x₀ hx hU hA hσ hrow ha hz R hR hbox
  have hKU : K ⊆ U := hK8.trans hsub
  refine ⟨r, hr, hrR, hsub, θ, hθ, hθc, hθone, hθs, K, hK, hKR, hK8, ?_⟩
  intro D hD
  obtain ⟨C, hC, solve⟩ := cuts D hD
  refine ⟨C, hC, ?_⟩
  intro H G T hc mg mt wg wt bG bT bH
  have approx (l s : Fin 4) :=
    the_same_smooth_coefficient_sequence_approximates_both_fourth_power_derivatives
      (C4 →L[ℂ] C4) U K hU hUB hK hKU (H l s) (G l s) (T l s)
      (hc l s).continuousOn (bounded_coefficient_mem_six hU hUB (hc l s) (bH l s))
      (fun j => ⟨(mg l s j).mono_measure Measure.restrict_le_self, wg l s j⟩)
      (fun j k => ⟨(mt l s j k).mono_measure Measure.restrict_le_self, wt l s j k⟩)
  choose F hF using approx
  exact solve H G T F hc (fun l s n => ((hF l s).1 n).1)
    (fun l s => (hF l s).2.1) mg mt (fun l s => (hF l s).2.2.1)
    (fun l s => (hF l s).2.2.2) (fun l s x hxK => bH l s x (hKU hxK)) bG bT bH

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (U : Set E4) (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (coord : (Fin 2 × Fin 2) ≃ Fin 4) (σ : Fin 4 → ℝ)
    (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
    (x₀ : E4), x₀ ∈ U → IsOpen U → U ⊆ Ball → (∀ i, ContDiff ℝ ∞ (A i)) →
    (∀ i, |σ i| = 1) →
    (∀ j x, x ∈ U → ∀ (u : C4) (s : Fin 2 × Fin 2),
      A j x u s = ∑ i : Fin 2 × Fin 2,
        (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
          a (coord s) j (coord i) x) • u i) →
    (∀ k j i, ContinuousAt (a k j i) x₀) →
    (∀ k j i, a k j i x₀ = 0) →
    ∀ R : ℝ, 0 < R →
    Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    ∃ r : ℝ, 0 < r ∧ 8 * r < R ∧
    Metric.closedBall x₀ (8 * r) ⊆ U ∧
    ∃ θ : E4 → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    EqOn θ 1 (Metric.closedBall x₀ r) ∧
    tsupport θ ⊆ Metric.ball x₀ (2 * r) ∧
    ∃ K : Set E4, IsCompact K ∧ K ⊆ Metric.ball x₀ R ∧
    K ⊆ Metric.closedBall x₀ (8 * r) ∧
    ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (H : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (G : Fin 4 → Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4),
    (∀ l s, Continuous (H l s)) →
    (∀ l s j, MemLp (G l s j) 4 volume) → (∀ l s j k, MemLp (T l s j k) 4 volume) →
    (∀ l s j, weakSixLocalDirection U (H l s) (G l s j) j) →
    (∀ l s j k, weakSixLocalDirection U (G l s j) (T l s j k) k) →
    (∀ l s j, (eLpNorm (G l s j) 4 volume).toReal ≤ D) →
    (∀ l s j k, (eLpNorm (T l s j k) 4 volume).toReal ≤ D) →
    (∀ l s x, x ∈ U → ‖H l s x‖ ≤ D) →
    ∀ v : Fin 4 → E4 → C4, (∀ s, MemLp (v s) 2 (volume.restrict U)) →
    let f := fun (l : Fin 4) (x : E4) => ∑ s : Fin 4, H l s x (v s x)
    let E := ∑ s : Fin 4, (eLpNorm (v s) 2 (volume.restrict U)).toReal
    (∀ (l : Fin 4) (φ : E4 → C4), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U \ Z →
      let adj := fun x : E4 =>
        -(∑ i : Fin 4, fderiv ℝ (fun y => (A i y).adjoint (φ y)) x
          (S4StereographicMetric.basis i)) + (0 : C4 →L[ℂ] C4).adjoint (φ x)
      Integrable (fun x => inner ℂ (φ x) (f l x)) ∧
      Integrable (fun x => inner ℂ (adj x) (v l x)) ∧
      (∫ x, inner ℂ (φ x) (f l x)) = ∫ x, inner ℂ (adj x) (v l x)) →
    let w₂ := fun (l : Fin 4) (x : E4) => θ x • v l x
    (∀ l, Function.support (w₂ l) ⊆ K ∧ MemLp (w₂ l) 2 volume ∧
      (eLpNorm (w₂ l) 2 volume).toReal ≤ C * E) ∧
  ∃ (U₁ : Fin 4 → Fin 4 → E4 → C4) (D₂ : Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
    (∀ l j, Function.support (U₁ l j) ⊆ K ∧ MemLp (U₁ l j) 2 volume ∧
      firstWeakJet (w₂ l) (U₁ l j) j ∧ (eLpNorm (U₁ l j) 2 volume).toReal ≤ C * E) ∧
    (∀ l j k, Function.support (D₂ l j k) ⊆ K ∧ MemLp (D₂ l j k) 2 volume ∧
      firstWeakJet (U₁ l j) (D₂ l j k) k ∧ (eLpNorm (D₂ l j k) 2 volume).toReal ≤ C * E) ∧
    ∀ l j k i, Function.support (Q l j k i) ⊆ K ∧ MemLp (Q l j k i) 2 volume ∧
      firstWeakJet (D₂ l j k) (Q l j k i) i ∧
      (eLpNorm (Q l j k i) 2 volume).toReal ≤ C * E := bounded_weak_coefficient_rows_supply_all_three_actual_coupled_cuts

end KnotHolonomy.ProofExecution20261113.OriginalBoundedWeakCoefficientRowsSupplyAllThreeActualCoupledCuts
