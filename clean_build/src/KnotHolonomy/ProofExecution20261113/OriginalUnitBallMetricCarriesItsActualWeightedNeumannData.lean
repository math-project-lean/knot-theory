import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3MetricDataHasItsActualWeightedCompatibility
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricPreservesItsActualWeightedLpSlots

noncomputable section
open Set Filter Function MeasureTheory
open scoped _root_.Topology ContDiff ENNReal NNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricCarriesItsActualWeightedNeumannData

universe u

private theorem max_mul_max_le {a b x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    max (a * x) (b * y) ≤ max a b * max x y :=
  max_le (mul_le_mul (le_max_left _ _) (le_max_left _ _) hx (ha.trans (le_max_left _ _)))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hy (ha.trans (le_max_left _ _)))

section PairNorms
variable {E₀ E₁ F₀ F₁ : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]

private theorem norm_prod_equiv_max_le (f : E₀ ≃L[ℝ] F₀) (g : E₁ ≃L[ℝ] F₁) {A B : ℝ}
    (hf : ‖f.toContinuousLinearMap‖ ≤ A) (hg : ‖g.toContinuousLinearMap‖ ≤ B) :
    ‖(f.prodCongr g).toContinuousLinearMap‖ ≤ max A B := by
  have hA : 0 ≤ A := (norm_nonneg _).trans hf
  refine ContinuousLinearMap.opNorm_le_bound _ (hA.trans (le_max_left _ _)) ?_
  intro x
  change max ‖f x.1‖ ‖g x.2‖ ≤ max A B * max ‖x.1‖ ‖x.2‖
  refine (max_le_max ?_ ?_).trans (max_mul_max_le hA (norm_nonneg _) (norm_nonneg _))
  · exact (f.toContinuousLinearMap.le_opNorm x.1).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
  · exact (g.toContinuousLinearMap.le_opNorm x.2).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))

private theorem norm_submodule_pair_equiv_le (P : Submodule ℝ (E₀ × E₁)) (Q : Submodule ℝ (F₀ × F₁))
    (f : E₀ ≃L[ℝ] F₀) (g : E₁ ≃L[ℝ] F₁) (e : P ≃L[ℝ] Q)
    (hRead : ∀ x : P, (e x).val = (f x.val.1, g x.val.2)) {A B : ℝ}
    (hf : ‖f.toContinuousLinearMap‖ ≤ A) (hg : ‖g.toContinuousLinearMap‖ ≤ B) :
    ‖e.toContinuousLinearMap‖ ≤ max A B := by
  have hA : 0 ≤ A := (norm_nonneg _).trans hf
  refine ContinuousLinearMap.opNorm_le_bound _ (hA.trans (le_max_left _ _)) ?_
  intro x
  change ‖(e x).val‖ ≤ max A B * ‖x.val‖
  rw [hRead x]
  change max ‖f x.val.1‖ ‖g x.val.2‖ ≤ max A B * max ‖x.val.1‖ ‖x.val.2‖
  refine (max_le_max ?_ ?_).trans (max_mul_max_le hA (norm_nonneg _) (norm_nonneg _))
  · exact (f.toContinuousLinearMap.le_opNorm x.val.1).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
  · exact (g.toContinuousLinearMap.le_opNorm x.val.2).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))

end PairNorms

private abbrev E4 := S4StereographicMetric.E4
private abbrev Sphere := ↥(Metric.sphere (0 : E4) 1)
private abbrev surface : Measure Sphere := (volume : Measure E4).toSphere

private abbrev correction {V : Type u} [Add V] [SMul ℝ V] (w : Sphere → ℝ)
    (h₀ : Sphere → V) (h₁ : Sphere × Sphere → V) (q : Sphere × Sphere) : V :=
  w q.2 • h₁ q + ((w q.2 - w q.1) *
    ((Real.arccos (inner ℝ (q.1 : E4) (q.2 : E4))) ^ (5 / 3 : ℝ))⁻¹) • h₀ q.1

private theorem correction_congr {V : Type u} [Add V] [SMul ℝ V] (w : Sphere → ℝ)
    {f₀ g₀ : Sphere → V} {f₁ g₁ : Sphere × Sphere → V}
    (h₀ : f₀ =ᵐ[surface] g₀) (h₁ : f₁ =ᵐ[surface.prod surface] g₁) :
    correction w f₀ f₁ =ᵐ[surface.prod surface] correction w g₀ g₁ := by
  have hFirst := (Measure.quasiMeasurePreserving_fst (μ := surface) (ν := surface)).ae_eq_comp h₀
  filter_upwards [hFirst, h₁] with q hq₀ hq₁
  change f₀ q.1 = g₀ q.1 at hq₀
  simp only [correction, hq₀, hq₁]

theorem the_same_unit_ball_metric_carries_its_actual_weighted_neumann_data :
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
      ∀ (Trace : Submodule ℝ (B₀ × B₁)) (Traceg : Submodule ℝ (B₀g × B₁g)),
        (Trace : Set (B₀ × B₁)) =
          {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun θ : S => a.1 θ)} →
        (Traceg : Set (B₀g × B₁g)) =
          {a | (fun q : S × S => a.2 q) =ᵐ[σg.prod σg] gap (fun θ : S => a.1 θ)} →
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
  have hCompatibility :=
    KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3MetricDataHasItsActualWeightedCompatibility.the_same_unit_ball_p3_metric_data_has_its_actual_weighted_compatibility.{u}
  have hSlots :=
    KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricPreservesItsActualWeightedLpSlots.the_same_unit_ball_metric_preserves_its_actual_weighted_lp_slots.{u}
  intro V _ _ _ E4 B S μ σ U B₀ B₁ dS gap
    ρ β mρ Mρ mβ Mβ Lβ K hρ hβ hmρ hmβ hMρ hMβ hLβ hK hρBounds hβBounds hβLip hKernel
    μg σg Ug B₀g B₁g Trace Traceg hTrace hTraceg D Dg C defect hDefect
  let : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨hPair, bulk, surf₀, surf₁, hBulkF, hBulkI, hSurf₀F, hSurf₀I, hSurf₁F, hSurf₁I,
    hBulkN, hBulkIN, hSurf₀N, hSurf₀IN, hSurf₁N, hSurf₁IN, _, hTraceEquiv⟩ :=
      hSlots V ρ β mρ Mρ mβ Mβ hρ hβ hmρ hmβ hMρ hMβ hρBounds hβBounds
  obtain ⟨sameTrace, hTraceF, hTraceI⟩ := hTraceEquiv Trace Traceg hTrace hTraceg
  obtain ⟨Mg, oldDefectg, hOldDefectg, hWeighted, hMgF, hMgI, hMgN, hMgIN, _, _⟩ :=
    hCompatibility V Trace hTrace defect hDefect ρ β mρ Mρ mβ Mβ Lβ K
      hρ hβ hmρ hmβ hMρ hMβ hLβ hK hρBounds hβBounds hβLip hKernel
  let N : Dg ≃L[ℝ] D := bulk.prodCongr sameTrace
  let M : Dg ≃L[ℝ] D := N.trans Mg
  let defectg : Dg →L[ℝ] V := defect.comp M.toContinuousLinearMap
  have hμac : μg ≪ μ := withDensity_absolutelyContinuous μ (fun x => ENNReal.ofReal (ρ x))
  have hσac : σg ≪ σ := withDensity_absolutelyContinuous σ (fun x => ENNReal.ofReal (β x))
  have hPairAc : σg.prod σg ≪ σ.prod σ := by
    rw [hPair]
    exact withDensity_absolutelyContinuous _ _
  have hNF (y : Dg) :
      ((fun x : E4 => (N y).1 x) =ᵐ[μ] fun x => y.1 x) ∧
      ((fun x : S => (N y).2.val.1 x) =ᵐ[σ] fun x => y.2.val.1 x) ∧
      ((fun q : S × S => (N y).2.val.2 q) =ᵐ[σ.prod σ] fun q => y.2.val.2 q) := by
    refine ⟨hBulkF y.1, ?_, ?_⟩
    · change (fun x : S => (sameTrace y.2).val.1 x) =ᵐ[σ] fun x => y.2.val.1 x
      rw [hTraceF y.2]
      exact hSurf₀F y.2.val.1
    · change (fun q : S × S => (sameTrace y.2).val.2 q) =ᵐ[σ.prod σ] fun q => y.2.val.2 q
      rw [hTraceF y.2]
      exact hSurf₁F y.2.val.2
  have hNI (y : D) :
      ((fun x : E4 => (N.symm y).1 x) =ᵐ[μg] fun x => y.1 x) ∧
      ((fun x : S => (N.symm y).2.val.1 x) =ᵐ[σg] fun x => y.2.val.1 x) ∧
      ((fun q : S × S => (N.symm y).2.val.2 q) =ᵐ[σg.prod σg] fun q => y.2.val.2 q) := by
    refine ⟨hBulkI y.1, ?_, ?_⟩
    · change (fun x : S => (sameTrace.symm y.2).val.1 x) =ᵐ[σg] fun x => y.2.val.1 x
      rw [hTraceI y.2]
      exact hSurf₀I y.2.val.1
    · change (fun q : S × S => (sameTrace.symm y.2).val.2 q) =ᵐ[σg.prod σg] fun q => y.2.val.2 q
      rw [hTraceI y.2]
      exact hSurf₁I y.2.val.2
  have hDefectVal (y : Dg) : defectg y = (∫ x : E4, y.1 x ∂μg) + (∫ x : S, y.2.val.1 x ∂σg) := by
    calc
      defectg y = oldDefectg (N y) :=
        (congrArg (fun F : D →L[ℝ] V => F (N y)) hOldDefectg).symm
      _ = (∫ x : E4, (N y).1 x ∂μg) + (∫ x : S, (N y).2.val.1 x ∂σg) := hWeighted (N y)
      _ = _ := congrArg₂ (· + ·) (integral_congr_ae (hμac.ae_eq (hNF y).1))
        (integral_congr_ae (hσac.ae_eq (hNF y).2.1))
  have hTraceNorm := norm_submodule_pair_equiv_le Traceg Trace surf₀ surf₁ sameTrace hTraceF hSurf₀N hSurf₁N
  have hTraceInvNorm := norm_submodule_pair_equiv_le Trace Traceg surf₀.symm surf₁.symm sameTrace.symm
    hTraceI hSurf₀IN hSurf₁IN
  have hNormN := norm_prod_equiv_max_le bulk sameTrace hBulkN hTraceNorm
  have hNormNI := norm_prod_equiv_max_le bulk.symm sameTrace.symm hBulkIN hTraceInvNorm
  have hNormM : ‖M.toContinuousLinearMap‖ ≤ (Mρ + 2 * Mβ + Lβ * K ^ (1 / 3 : ℝ)) *
      max (mρ⁻¹ ^ (1 / 3 : ℝ)) (max (mβ⁻¹ ^ (1 / 3 : ℝ)) ((mβ ^ 2)⁻¹ ^ (1 / 3 : ℝ))) := by
    change ‖Mg.toContinuousLinearMap.comp N.toContinuousLinearMap‖ ≤ _
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul hMgN hNormN (norm_nonneg N.toContinuousLinearMap)
      ((norm_nonneg Mg.toContinuousLinearMap).trans hMgN)
  have hNormMI : ‖M.symm.toContinuousLinearMap‖ ≤
      max (Mρ ^ (1 / 3 : ℝ)) (max (Mβ ^ (1 / 3 : ℝ)) ((Mβ ^ 2) ^ (1 / 3 : ℝ))) *
        (mρ⁻¹ + 2 * mβ⁻¹ + (Lβ / mβ ^ 2) * K ^ (1 / 3 : ℝ)) := by
    change ‖N.symm.toContinuousLinearMap.comp Mg.symm.toContinuousLinearMap‖ ≤ _
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul hNormNI hMgIN (norm_nonneg Mg.symm.toContinuousLinearMap)
      ((norm_nonneg N.symm.toContinuousLinearMap).trans hNormNI)
  let Y := LinearMap.ker defect.toLinearMap
  let Yg := LinearMap.ker defectg.toLinearMap
  let carry : Yg ≃L[ℝ] Y := M.ofSubmodule' Y
  refine ⟨M, defectg, rfl, hDefectVal, ?_, ?_, hNormM, hNormMI, defectg.isClosed_ker,
    carry, fun y => rfl, fun y => rfl⟩
  · intro y
    have hRaw := hMgF (N y)
    obtain ⟨h₀, h₁, h₂⟩ := hNF y
    refine ⟨hRaw.1.trans ?_, hRaw.2.1.trans ?_,
      hRaw.2.2.trans (correction_congr β h₁ h₂)⟩
    · filter_upwards [h₀] with x hx using congrArg (fun v : V => ρ x • v) hx
    · filter_upwards [h₁] with x hx using congrArg (fun v : V => β x • v) hx
  · intro y
    have hRaw := hMgI y
    have hNative := hNI (Mg.symm y)
    exact ⟨hNative.1.trans (hμac.ae_eq hRaw.1),
      hNative.2.1.trans (hσac.ae_eq hRaw.2.1), hNative.2.2.trans (hPairAc.ae_eq hRaw.2.2)⟩

#print axioms the_same_unit_ball_metric_carries_its_actual_weighted_neumann_data

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricCarriesItsActualWeightedNeumannData
