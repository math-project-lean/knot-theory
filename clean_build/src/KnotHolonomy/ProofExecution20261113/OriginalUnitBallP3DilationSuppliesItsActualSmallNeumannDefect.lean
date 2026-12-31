import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3MetricDefectHasItsActualGreenRows
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricDilationMakesItsActualCoefficientDefectSmall
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereTraceHasItsActualChordCapKernel

noncomputable section

open Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3DilationSuppliesItsActualSmallNeumannDefect


private abbrev E4 := S4StereographicMetric.E4
private abbrev μ : Measure E4 := (volume : Measure E4).restrict (Metric.ball 0 1)
private abbrev b := S4StereographicMetric.basis

private abbrev OriginalSmallMetricDefectType : Prop :=
  let E4 := S4StereographicMetric.E4
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let S := ↥(Metric.sphere (0 : E4) 1)
  let σ : Measure S := (volume : Measure E4).toSphere
  let B := Metric.ball (0 : E4) 1
  let μ := (volume : Measure E4).restrict B
  let b := S4StereographicMetric.basis
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let U := Lp V 3 μ
  let B₀ := Lp V 3 σ
  let B₁ := Lp V 3 (σ.prod σ)
  let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
  let gap := fun (h : S → V) (q : S × S) =>
    ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
  let weak := fun (a : U × (Fin 4 → U)) =>
    ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) =
        -(∫ x : E4, (fderiv ℝ ψ x (b i)) • a.1 x ∂μ)
  let agrees := fun (F : E4 → V) (a : U × (Fin 4 → U)) =>
    (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
    ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] (fun x : E4 => fderiv ℝ F x (b i))
  ∀ (Trace : Submodule ℝ (B₀ × B₁)),
    (Trace : Set (B₀ × B₁)) =
      {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun x : S => a.1 x)} →
    CompleteSpace Trace →
    ∃ X : Submodule ℝ (U × (Fin 4 → U)),
      (X : Set (U × (Fin 4 → U))) = {a | weak a} ∧
      ∃ (tr : X →L[ℝ] Trace) (C : ℝ), 0 < C ∧ ‖tr‖ ≤ C ∧
        (∀ F : E4 → V, ContDiff ℝ ∞ F → HasCompactSupport F →
          ∃ a : X, agrees F a.val) ∧
        (∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F → agrees F a.val →
          (fun x : S => (tr a).val.1 x) =ᵐ[σ] (fun x : S => F (x : E4)) ∧
          (fun q : S × S => (tr a).val.2 q) =ᵐ[σ.prod σ] gap (fun x : S => F (x : E4))) ∧
        (∀ a : X, ∃ (F : ℕ → E4 → V) (approximants : ℕ → X),
          (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ agrees (F n) (approximants n).val) ∧
          Tendsto approximants atTop (nhds a) ∧ Tendsto (fun n => tr (approximants n)) atTop (nhds (tr a))) ∧
        (∀ (a : X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → ∀ i : Fin 4,
          (∫ x : E4, (fderiv ℝ ψ x (b i)) • a.val.1 x ∂μ) =
            -(∫ x : E4, ψ x • a.val.2 i x ∂μ) +
              (∫ θ : S, (ψ (θ : E4) * (θ : E4) i) • (tr a).val.1 θ ∂σ)) ∧
        let Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U))
        ∀ (W : Submodule ℝ Jets),
          (W : Set Jets) = {a | weak (a.1, a.2.1) ∧ ∀ i : Fin 4, weak (a.2.1 i, a.2.2 i)} →
          let Data := U × Trace
          ∀ (avg : W →L[ℝ] V) (defect : Data →L[ℝ] V),
            (∀ y : Data, defect y =
              (∫ x : E4, y.1 x ∂μ) + (∫ θ : S, y.2.val.1 θ ∂σ)) →
            let Wa := LinearMap.ker avg.toLinearMap
            let Ya := LinearMap.ker defect.toLinearMap
            ∃ grad : Wa →L[ℝ] (Fin 4 → X),
              (ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Wa) (F := Fin 4 → X) (σ₁₂ := RingHom.id ℝ) grad) ≤ 1 ∧
              (∀ (a : Wa) (j : Fin 4), (grad a j).val =
                (a.val.val.2.1 j, a.val.val.2.2 j)) ∧
              ∀ (g : E4 → Matrix (Fin 4) (Fin 4) ℝ) (Λ : ℝ),
                0 ≤ Λ →
                (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
                (∀ x ∈ Metric.closedBall (0 : E4) 1, (g x).PosDef) → g 0 = 1 →
                ∃ (ρ : E4 → ℝ) (G : E4 → Matrix (Fin 4) (Fin 4) ℝ),
                  ContDiff ℝ ∞ ρ ∧
                  (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) ∧
                  (∀ x ∈ Metric.closedBall (0 : E4) 1,
                    ρ x = Real.sqrt (g x).det ∧ 0 < ρ x ∧ G x = ρ x • (g x)⁻¹) ∧
                  G 0 = 1 ∧
                  ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
                    ∀ r : ℝ, 0 < r → r ≤ r₀ →
                      let Dg := fun x : E4 => G (r • x) - (1 : Matrix (Fin 4) (Fin 4) ℝ)
                      ∃ E : Wa →L[ℝ] Ya,
                        (ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Wa) (F := Ya) (σ₁₂ := RingHom.id ℝ) E) ≤ (2 * (Λ + 1))⁻¹ ∧
                        ∀ a : Wa,
                          ((fun x : E4 => (E a).val.1 x) =ᵐ[μ]
                            fun x => ∑ i : Fin 4, ∑ j : Fin 4,
                              ((fderiv ℝ (fun y => Dg y i j) x (b i)) • (grad a j).val.1 x +
                                Dg x i j • (grad a j).val.2 i x)) ∧
                          ((fun θ : S => (E a).val.2.val.1 θ) =ᵐ[σ]
                            fun θ => -(∑ i : Fin 4, ∑ j : Fin 4,
                              ((θ : E4) i * Dg (θ : E4) i j) • (tr (grad a j)).val.1 θ)) ∧
                          ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ →
                            (∑ i : Fin 4, ∫ x : E4, (fderiv ℝ ψ x (b i)) •
                              (∑ j : Fin 4, Dg x i j • (grad a j).val.1 x) ∂μ) =
                              -(∫ x : E4, ψ x • (E a).val.1 x ∂μ) -
                                (∫ θ : S, ψ (θ : E4) • (E a).val.2.val.1 θ ∂σ)

set_option backward.isDefEq.respectTransparency true in
private theorem sufficiently_small_defect : OriginalSmallMetricDefectType := by
  intro Trace hTrace hComplete
  have hActual := OriginalUnitBallP3MetricDefectHasItsActualGreenRows.the_same_unit_ball_p3_metric_defect_has_its_actual_green_rows Trace hTrace hComplete
  let X := hActual.choose
  have hX := hActual.choose_spec.1
  have hRest := hActual.choose_spec.2
  let tr := hRest.choose
  have hConstant := hRest.choose_spec
  let C := hConstant.choose
  have hClaims := hConstant.choose_spec
  have hC := hClaims.1
  have hTr := hClaims.2.1
  have hSmoothJet := hClaims.2.2.1
  have hRead := hClaims.2.2.2.1
  have hApprox := hClaims.2.2.2.2.1
  have hGreen := hClaims.2.2.2.2.2.1
  have hDefect := hClaims.2.2.2.2.2.2
  refine ⟨X, hX, tr, C, hC, hTr, hSmoothJet, hRead, hApprox, hGreen, ?_⟩
  have hSphere := OriginalUnitBallP3SphereTraceHasItsActualChordCapKernel.the_same_original_sphere_trace_has_its_actual_chord_cap_kernel
  have hChord := hSphere.1
  have hKernelBound := hSphere.2
  let K := hKernelBound.choose
  have hK := hKernelBound.choose_spec.1
  have hKernel := hKernelBound.choose_spec.2.2
  try dsimp only
  intro W hW avg defect hDefectFormula
  have hGradient := hDefect W hW avg defect hDefectFormula
  let grad := hGradient.choose
  have hGrad := hGradient.choose_spec.1
  have hGradRead := hGradient.choose_spec.2.1
  have hRows := hGradient.choose_spec.2.2
  refine ⟨grad, hGrad, hGradRead, ?_⟩
  intro g Λ hΛ hSmooth hPosDef hOrigin
  have hDilationData :=
    OriginalUnitBallMetricDilationMakesItsActualCoefficientDefectSmall.the_same_unit_ball_metric_dilation_makes_its_actual_coefficient_defect_small
      g hSmooth hPosDef hOrigin
  let ρ := hDilationData.choose
  have hCoefficients := hDilationData.choose_spec
  let G := hCoefficients.choose
  have hDilated := hCoefficients.choose_spec
  have hρ := hDilated.1
  have hG := hDilated.2.1
  have hCoeff := hDilated.2.2.1
  have hGOrigin := hDilated.2.2.2.1
  have hDilation := hDilated.2.2.2.2
  let A : ℝ := 16 * (1 + (2 + K ^ (1 / 3 : ℝ)) * C)
  let budget : ℝ := (2 * (Λ + 1))⁻¹
  let δ : ℝ := budget / (2 * A)
  have hA : 0 < A := by dsimp [A]; positivity
  have hBudget : 0 < budget := by dsimp [budget]; positivity
  have hδ : 0 < δ := div_pos hBudget (mul_pos (by norm_num) hA)
  have hTarget : A * (δ + δ) = budget := calc
    A * (δ + δ) = δ * (2 * A) := by ring
    _ = budget := div_mul_cancel₀ _ (ne_of_gt (mul_pos (by norm_num) hA))
  have hRadius := hDilation δ hδ
  let r₀ := hRadius.choose
  have hr₀ := hRadius.choose_spec.1
  have hr₀one := hRadius.choose_spec.2.1
  have hSmall := hRadius.choose_spec.2.2
  refine ⟨ρ, G, hρ, hG, hCoeff, hGOrigin, r₀, hr₀, hr₀one, ?_⟩
  try dsimp only
  intro r hr hrle
  let Dg := fun x : E4 => G (r • x) - (1 : Matrix (Fin 4) (Fin 4) ℝ)
  have hSmallOnBall := (hSmall r hr hrle).2
  have hClosed : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : E4) 1 :=
    (ae_restrict_mem (μ := (volume : Measure E4)) measurableSet_ball).mono
      fun _ hx => Metric.ball_subset_closedBall hx
  have hScale : ContDiff ℝ ∞ (fun x : E4 => r • x) := contDiff_const_smul r
  have hDg : ∀ i j, ContDiff ℝ ∞ (fun x : E4 => Dg x i j) := by
    intro i j
    change ContDiff ℝ ∞ (fun x : E4 => G (r • x) i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j)
    exact ((hG i j).comp hScale).sub contDiff_const
  have hValue : ∀ i j, ∀ᵐ x ∂μ, |Dg x i j| ≤ δ := by
    intro i j
    filter_upwards [hClosed] with x hx
    exact (hSmallOnBall x hx i j).1
  have hDerivative : ∀ i j k, ∀ᵐ x ∂μ,
      |fderiv ℝ (fun y : E4 => Dg y i j) x (b k)| ≤ δ := by
    intro i j k
    filter_upwards [hClosed] with x hx
    change |fderiv ℝ (fun y : E4 => G (r • y) i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) x (b k)| ≤ δ
    rw [fderiv_sub_const]
    exact ((hSmallOnBall x hx i j).2 k).2
  have hSupplied := hRows Dg δ δ K hδ.le hδ.le hK hDg hValue hDerivative hKernel hChord
  let E := hSupplied.choose
  have hE := hSupplied.choose_spec.1
  have hRowsE := hSupplied.choose_spec.2
  refine ⟨E, hE.trans ?_, hRowsE⟩
  exact hTarget.le

theorem the_same_unit_ball_p3_dilation_supplies_its_actual_small_neumann_defect :
let E4 := S4StereographicMetric.E4
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let S := ↥(Metric.sphere (0 : E4) 1)
  let σ : Measure S := (volume : Measure E4).toSphere
  let B := Metric.ball (0 : E4) 1
  let μ := (volume : Measure E4).restrict B
  let b := S4StereographicMetric.basis
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let U := Lp V 3 μ
  let B₀ := Lp V 3 σ
  let B₁ := Lp V 3 (σ.prod σ)
  let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
  let gap := fun (h : S → V) (q : S × S) =>
    ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
  let weak := fun (a : U × (Fin 4 → U)) =>
    ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) =
        -(∫ x : E4, (fderiv ℝ ψ x (b i)) • a.1 x ∂μ)
  let agrees := fun (F : E4 → V) (a : U × (Fin 4 → U)) =>
    (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
    ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] (fun x : E4 => fderiv ℝ F x (b i))
  ∀ (Trace : Submodule ℝ (B₀ × B₁)),
    (Trace : Set (B₀ × B₁)) =
      {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun x : S => a.1 x)} →
    CompleteSpace Trace →
    ∃ X : Submodule ℝ (U × (Fin 4 → U)),
      (X : Set (U × (Fin 4 → U))) = {a | weak a} ∧
      ∃ (tr : X →L[ℝ] Trace) (C : ℝ), 0 < C ∧ ‖tr‖ ≤ C ∧
        (∀ F : E4 → V, ContDiff ℝ ∞ F → HasCompactSupport F →
          ∃ a : X, agrees F a.val) ∧
        (∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F → agrees F a.val →
          (fun x : S => (tr a).val.1 x) =ᵐ[σ] (fun x : S => F (x : E4)) ∧
          (fun q : S × S => (tr a).val.2 q) =ᵐ[σ.prod σ] gap (fun x : S => F (x : E4))) ∧
        (∀ a : X, ∃ (F : ℕ → E4 → V) (approximants : ℕ → X),
          (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ agrees (F n) (approximants n).val) ∧
          Tendsto approximants atTop (nhds a) ∧ Tendsto (fun n => tr (approximants n)) atTop (nhds (tr a))) ∧
        (∀ (a : X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → ∀ i : Fin 4,
          (∫ x : E4, (fderiv ℝ ψ x (b i)) • a.val.1 x ∂μ) =
            -(∫ x : E4, ψ x • a.val.2 i x ∂μ) +
              (∫ θ : S, (ψ (θ : E4) * (θ : E4) i) • (tr a).val.1 θ ∂σ)) ∧
        let Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U))
        ∀ (W : Submodule ℝ Jets),
          (W : Set Jets) = {a | weak (a.1, a.2.1) ∧ ∀ i : Fin 4, weak (a.2.1 i, a.2.2 i)} →
          let Data := U × Trace
          ∀ (avg : W →L[ℝ] V) (defect : Data →L[ℝ] V),
            (∀ y : Data, defect y =
              (∫ x : E4, y.1 x ∂μ) + (∫ θ : S, y.2.val.1 θ ∂σ)) →
            let Wa := LinearMap.ker avg.toLinearMap
            let Ya := LinearMap.ker defect.toLinearMap
            ∃ grad : Wa →L[ℝ] (Fin 4 → X),
              (ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Wa) (F := Fin 4 → X) (σ₁₂ := RingHom.id ℝ) grad) ≤ 1 ∧
              (∀ (a : Wa) (j : Fin 4), (grad a j).val =
                (a.val.val.2.1 j, a.val.val.2.2 j)) ∧
              ∀ (g : E4 → Matrix (Fin 4) (Fin 4) ℝ) (Λ : ℝ),
                0 ≤ Λ →
                (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
                (∀ x ∈ Metric.closedBall (0 : E4) 1, (g x).PosDef) → g 0 = 1 →
                ∃ (ρ : E4 → ℝ) (G : E4 → Matrix (Fin 4) (Fin 4) ℝ),
                  ContDiff ℝ ∞ ρ ∧
                  (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) ∧
                  (∀ x ∈ Metric.closedBall (0 : E4) 1,
                    ρ x = Real.sqrt (g x).det ∧ 0 < ρ x ∧ G x = ρ x • (g x)⁻¹) ∧
                  G 0 = 1 ∧
                  ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
                    ∀ r : ℝ, 0 < r → r ≤ r₀ →
                      let Dg := fun x : E4 => G (r • x) - (1 : Matrix (Fin 4) (Fin 4) ℝ)
                      ∃ E : Wa →L[ℝ] Ya,
                        (ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Wa) (F := Ya) (σ₁₂ := RingHom.id ℝ) E) ≤ (2 * (Λ + 1))⁻¹ ∧
                        ∀ a : Wa,
                          ((fun x : E4 => (E a).val.1 x) =ᵐ[μ]
                            fun x => ∑ i : Fin 4, ∑ j : Fin 4,
                              ((fderiv ℝ (fun y => Dg y i j) x (b i)) • (grad a j).val.1 x +
                                Dg x i j • (grad a j).val.2 i x)) ∧
                          ((fun θ : S => (E a).val.2.val.1 θ) =ᵐ[σ]
                            fun θ => -(∑ i : Fin 4, ∑ j : Fin 4,
                              ((θ : E4) i * Dg (θ : E4) i j) • (tr (grad a j)).val.1 θ)) ∧
                          ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ →
                            (∑ i : Fin 4, ∫ x : E4, (fderiv ℝ ψ x (b i)) •
                              (∑ j : Fin 4, Dg x i j • (grad a j).val.1 x) ∂μ) =
                              -(∫ x : E4, ψ x • (E a).val.1 x ∂μ) -
                                (∫ θ : S, ψ (θ : E4) • (E a).val.2.val.1 θ ∂σ) := by
  exact sufficiently_small_defect

#print axioms the_same_unit_ball_p3_dilation_supplies_its_actual_small_neumann_defect

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3DilationSuppliesItsActualSmallNeumannDefect
