import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricCarriesItsActualWeightedNeumannData
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricPreservesItsActualWeightedLpSlots

noncomputable section
open Set Filter Function MeasureTheory
open scoped _root_.Topology ContDiff ENNReal NNReal InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricConstructsItsActualWeightedNeumannTrace

universe u

open private density_comparison pair_gap_ae_eq from KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricPreservesItsActualWeightedLpSlots

theorem the_same_unit_ball_metric_constructs_its_actual_weighted_neumann_trace :
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
    let E4 := S4StereographicMetric.E4
    let B := Metric.ball (0 : E4) 1
    let S := ↥(Metric.sphere (0 : E4) 1)
    let μ := (volume : Measure E4).restrict B
    let σ : Measure S := (volume : Measure E4).toSphere
    letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let U := Lp V 3 μ
    let B₀ := Lp V 3 σ
    let B₁ := Lp V 3 (σ.prod σ)
    let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
    let gap := fun (h : S → V) (q : S × S) =>
      ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
    ∀ (ρ : E4 → ℝ) (β : S → ℝ) (mρ Mρ mβ Mβ Lβ K : ℝ),
      Measurable ρ → Measurable β →
      0 < mρ → 0 < mβ → 0 ≤ Mρ → 0 ≤ Mβ → 0 ≤ Lβ → 0 < K →
      (∀ᵐ x ∂μ, mρ ≤ ρ x ∧ ρ x ≤ Mρ) →
      (∀ θ : S, mβ ≤ β θ ∧ β θ ≤ Mβ) →
      (∀ x y : S, |β y - β x| ≤ Lβ * dS x y) →
      (∀ x : S,
        Integrable (fun y : S => ((dS x y) ^ 2)⁻¹) σ ∧
        (∫ y : S, ((dS x y) ^ 2)⁻¹ ∂σ) ≤ K) →
      let μg := μ.withDensity (fun x => ENNReal.ofReal (ρ x))
      let σg := σ.withDensity (fun x => ENNReal.ofReal (β x))
      let Ug := Lp V 3 μg
      let B₀g := Lp V 3 σg
      let B₁g := Lp V 3 (σg.prod σg)
      ∀ (Trace : Submodule ℝ (B₀ × B₁)),
        (Trace : Set (B₀ × B₁)) =
          {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun θ : S => a.1 θ)} →
        IsClosed (Trace : Set (B₀ × B₁)) →
        ∃ Traceg : Submodule ℝ (B₀g × B₁g),
          (Traceg : Set (B₀g × B₁g)) =
            {a | (fun q : S × S => a.2 q) =ᵐ[σg.prod σg] gap (fun θ : S => a.1 θ)} ∧
          IsClosed (Traceg : Set (B₀g × B₁g)) ∧ CompleteSpace Traceg ∧
          ∃ reencode : Traceg ≃L[ℝ] Trace,
            (∀ h : Traceg,
              (fun θ : S => (reencode h).val.1 θ) =ᵐ[σ] (fun θ => h.val.1 θ) ∧
              (fun q : S × S => (reencode h).val.2 q) =ᵐ[σ.prod σ] (fun q => h.val.2 q)) ∧
            (∀ h : Trace,
              (fun θ : S => (reencode.symm h).val.1 θ) =ᵐ[σg] (fun θ => h.val.1 θ) ∧
              (fun q : S × S => (reencode.symm h).val.2 q) =ᵐ[σg.prod σg] (fun q => h.val.2 q)) ∧
            let D := U × Trace
            let Dg := Ug × Traceg
            let C := fun (b : S → ℝ) (h₀ : S → V) (h₁ : S × S → V) (q : S × S) =>
              b q.2 • h₁ q + ((b q.2 - b q.1) * ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹) • h₀ q.1
            ∀ (defect : D →L[ℝ] V),
              (∀ y : D, defect y = (∫ x : E4, y.1 x ∂μ) + (∫ x : S, y.2.val.1 x ∂σ)) →
              ∃ (M : Dg ≃L[ℝ] D) (defectg : Dg →L[ℝ] V),
                defectg = defect.comp M.toContinuousLinearMap ∧
                (∀ y : Dg, defectg y = (∫ x : E4, y.1 x ∂μg) + (∫ x : S, y.2.val.1 x ∂σg)) ∧
                (∀ y : Dg,
                  (fun x : E4 => (M y).1 x) =ᵐ[μ] (fun x => ρ x • y.1 x) ∧
                  (fun θ : S => (M y).2.val.1 θ) =ᵐ[σ] (fun θ => β θ • y.2.val.1 θ) ∧
                  (fun q : S × S => (M y).2.val.2 q) =ᵐ[σ.prod σ]
                    C β (fun θ => y.2.val.1 θ) (fun q => y.2.val.2 q)) ∧
                (∀ y : D,
                  (fun x : E4 => (M.symm y).1 x) =ᵐ[μg] (fun x => (ρ x)⁻¹ • y.1 x) ∧
                  (fun θ : S => (M.symm y).2.val.1 θ) =ᵐ[σg] (fun θ => (β θ)⁻¹ • y.2.val.1 θ) ∧
                  (fun q : S × S => (M.symm y).2.val.2 q) =ᵐ[σg.prod σg]
                    C (fun θ => (β θ)⁻¹) (fun θ => y.2.val.1 θ) (fun q => y.2.val.2 q)) ∧
                ‖M.toContinuousLinearMap‖ ≤
                  (Mρ + 2 * Mβ + Lβ * K ^ (1 / 3 : ℝ)) *
                    max (mρ⁻¹ ^ (1 / 3 : ℝ)) (max (mβ⁻¹ ^ (1 / 3 : ℝ)) ((mβ ^ 2)⁻¹ ^ (1 / 3 : ℝ))) ∧
                ‖M.symm.toContinuousLinearMap‖ ≤
                  max (Mρ ^ (1 / 3 : ℝ)) (max (Mβ ^ (1 / 3 : ℝ)) ((Mβ ^ 2) ^ (1 / 3 : ℝ))) *
                    (mρ⁻¹ + 2 * mβ⁻¹ + (Lβ / mβ ^ 2) * K ^ (1 / 3 : ℝ)) ∧
                let Y := LinearMap.ker defect.toLinearMap
                let Yg := LinearMap.ker defectg.toLinearMap
                IsClosed (Yg : Set Dg) ∧
                ∃ carry : Yg ≃L[ℝ] Y,
                  (∀ y : Yg, (carry y).val = M y.val) ∧
                  (∀ y : Y, (carry.symm y).val = M.symm y.val) := by
  have hData :=
    KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricCarriesItsActualWeightedNeumannData.the_same_unit_ball_metric_carries_its_actual_weighted_neumann_data.{u}
  have hSlots :=
    KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricPreservesItsActualWeightedLpSlots.the_same_unit_ball_metric_preserves_its_actual_weighted_lp_slots.{u}
  intro V _ _ _ E4 B S μ σ U B₀ B₁ dS gap
    ρ β mρ Mρ mβ Mβ Lβ K hρ hβ hmρ hmβ hMρ hMβ hLβ hK hρBounds hβBounds hβLip hKernel
    μg σg Ug B₀g B₁g Trace hTrace hClosed
  let : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨hPair, _, surf₀, surf₁, _, _, hSurf₀, hSurf₀g, hSurf₁, hSurf₁g,
    _, _, _, _, _, _, _, hTraceEquiv⟩ :=
      hSlots V ρ β mρ Mρ mβ Mβ hρ hβ hmρ hmβ hMρ hMβ hρBounds hβBounds
  let e : (B₀g × B₁g) ≃L[ℝ] (B₀ × B₁) := surf₀.prodCongr surf₁
  let Traceg := Trace.comap e.toLinearEquiv.toLinearMap
  have hPairRange : ∀ᵐ q ∂σ.prod σ, mβ ^ 2 ≤ β q.1 * β q.2 ∧ β q.1 * β q.2 ≤ Mβ ^ 2 := by
    apply Eventually.of_forall
    intro q
    have hNon (θ : S) : 0 ≤ β θ := hmβ.le.trans (hβBounds θ).1
    rw [pow_two, pow_two]
    exact ⟨mul_le_mul (hβBounds q.1).1 (hβBounds q.2).1 hmβ.le (hNon q.1),
      mul_le_mul (hβBounds q.1).2 (hβBounds q.2).2 (hNon q.2) hMβ⟩
  have hPairCompare :=
    density_comparison (σ.prod σ) (fun q => β q.1 * β q.2) (pow_pos hmβ 2) hPairRange
  rw [← hPair] at hPairCompare
  have hPairAC : σ.prod σ ≪ σg.prod σg := Measure.absolutelyContinuous_of_le_smul hPairCompare.1
  have hPairACg : σg.prod σg ≪ σ.prod σ := Measure.absolutelyContinuous_of_le_smul hPairCompare.2
  have hTraceg : (Traceg : Set (B₀g × B₁g)) =
      {a | (fun q : S × S => a.2 q) =ᵐ[σg.prod σg] gap (fun θ : S => a.1 θ)} := by
    ext a
    change e a ∈ (Trace : Set (B₀ × B₁)) ↔ _
    rw [hTrace]
    change ((fun q : S × S => (e a).2 q) =ᵐ[σ.prod σ] gap (fun θ : S => (e a).1 θ)) ↔
      ((fun q : S × S => a.2 q) =ᵐ[σg.prod σg] gap (fun θ : S => a.1 θ))
    have hSecond : (fun q : S × S => (e a).2 q) =ᵐ[σ.prod σ] fun q => a.2 q := hSurf₁ a.2
    have hGap : gap (fun θ : S => (e a).1 θ) =ᵐ[σ.prod σ] gap (fun θ : S => a.1 θ) :=
      pair_gap_ae_eq (fun q : S × S => ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹) (hSurf₀ a.1)
    exact ⟨fun ha => hPairACg.ae_eq (hSecond.symm.trans (ha.trans hGap)),
      fun ha => hSecond.trans ((hPairAC.ae_eq ha).trans hGap.symm)⟩
  have hTracegClosed : IsClosed (Traceg : Set (B₀g × B₁g)) := hClosed.preimage e.continuous
  have hTracegComplete : CompleteSpace Traceg := hTracegClosed.isComplete.completeSpace_coe
  obtain ⟨reencode, hRead, hReadg⟩ := hTraceEquiv Trace Traceg hTrace hTraceg
  refine ⟨Traceg, hTraceg, hTracegClosed, hTracegComplete, reencode, ?_, ?_, ?_⟩
  · intro h
    rw [hRead h]
    exact ⟨hSurf₀ h.val.1, hSurf₁ h.val.2⟩
  · intro h
    rw [hReadg h]
    exact ⟨hSurf₀g h.val.1, hSurf₁g h.val.2⟩
  · exact hData V ρ β mρ Mρ mβ Mβ Lβ K hρ hβ hmρ hmβ hMρ hMβ hLβ hK
      hρBounds hβBounds hβLip hKernel Trace Traceg hTrace hTraceg

#print axioms the_same_unit_ball_metric_constructs_its_actual_weighted_neumann_trace

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricConstructsItsActualWeightedNeumannTrace
