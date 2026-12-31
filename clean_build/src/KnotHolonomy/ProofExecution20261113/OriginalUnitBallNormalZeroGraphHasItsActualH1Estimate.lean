import KnotHolonomy.ProofExecution20261113.OriginalUnitBallNormalZeroGraphHasItsActualSmoothCore
import KnotHolonomy.ProofExecution20261113.OriginalNormalZeroAdjointBallHasItsActualH1Control

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallNormalZeroGraphHasItsActualH1Estimate

def ExpectedActualNormalZeroGraphH1 : Prop :=
  let E4 := S4StereographicMetric.E4
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let B := Metric.ball (0 : E4) 1
  let S := ↥(Metric.sphere (0 : E4) 1)
  let μ := (volume : Measure E4).restrict B
  let σ : Measure S := (volume : Measure E4).toSphere
  let b := S4StereographicMetric.basis
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let U := Lp V 2 μ
  let B₀ := Lp V 2 σ
  let Jets := U × (Fin 4 → U)
  let weak := fun (a : Jets) =>
    ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) =
        -(∫ x : E4, fderiv ℝ ψ x (b i) • a.1 x ∂μ)
  let agrees := fun (a : Jets) (F : E4 → V) =>
    (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
    ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] fun x => fderiv ℝ F x (b i)
  ∃ (X : Submodule ℝ Jets) (tr : X →L[ℝ] B₀),
    (X : Set Jets) = {a | weak a} ∧ IsClosed (X : Set Jets) ∧ CompleteSpace X ∧
    (∀ a b : X, a.val.1 = b.val.1 → a = b) ∧
    (∀ (a : X) (F : E4 → V), ContDiff ℝ ∞ F → HasCompactSupport F → agrees a.val F →
      (fun θ : S => tr a θ) =ᵐ[σ] fun θ => F (θ : E4)) ∧
    (∀ a : X, ∃ (F : ℕ → E4 → V) (v : ℕ → X),
      (∀ m, ContDiff ℝ ∞ (F m) ∧ HasCompactSupport (F m) ∧ agrees (v m).val (F m)) ∧
      Tendsto v atTop (nhds a)) ∧
    (∀ (a : X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → ∀ i : Fin 4,
      Integrable (fun x : E4 => ψ x • a.val.2 i x) μ ∧
      Integrable (fun x : E4 => fderiv ℝ ψ x (b i) • a.val.1 x) μ ∧
      Integrable (fun θ : S => (ψ (θ : E4) * (θ : E4) i) • tr a θ) σ ∧
      (∫ x : E4, ψ x • a.val.2 i x ∂μ) +
        (∫ x : E4, fderiv ℝ ψ x (b i) • a.val.1 x ∂μ) =
        ∫ θ : S, (ψ (θ : E4) * (θ : E4) i) • tr a θ ∂σ) ∧
    let div := fun (a : Fin 4 → X) (x : E4) => ∑ i : Fin 4, (a i).val.2 i x
    let normal := fun (a : Fin 4 → X) (θ : S) => ∑ i : Fin 4, (θ : E4) i • tr (a i) θ
    (∀ (a : Fin 4 → X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ →
      (∫ x : E4, ψ x • div a x ∂μ) +
        (∫ x : E4, ∑ i : Fin 4, fderiv ℝ ψ x (b i) • (a i).val.1 x ∂μ) =
        ∫ θ : S, ψ (θ : E4) • normal a θ ∂σ) ∧
    (∀ a : Fin 4 → X, normal a =ᵐ[σ] (0 : S → V) →
      (∫ x : E4, div a x ∂μ) = 0 ∧
      ∀ i : Fin 4, (∫ x : E4, (a i).val.1 x ∂μ) =
        -(∫ x : E4, x i • div a x ∂μ)) ∧
    (∀ a : Fin 4 → X, normal a =ᵐ[σ] (0 : S → V) →
      ∃ (F : ℕ → Fin 4 → E4 → V) (v : ℕ → Fin 4 → X),
        (∀ n i, ContDiff ℝ ∞ (F n i) ∧ HasCompactSupport (F n i) ∧
          agrees (v n i).val (F n i)) ∧
        (∀ n x, x ∈ Metric.sphere (0 : E4) 1 → (∑ i : Fin 4, x i • F n i x) = 0) ∧
        Tendsto v atTop (nhds a)) ∧
    ∀ a : Fin 4 → X, normal a =ᵐ[σ] (0 : S → V) →
      (∑ i : Fin 4, ‖(a i).val.1‖ ^ 2) +
        (∑ k : Fin 4, ∑ i : Fin 4, ‖(a i).val.2 k‖ ^ 2) ≤
        (70 : ℝ) * ((1 / 2 : ℝ) *
          (∑ k : Fin 4, ∑ i : Fin 4, ‖(a i).val.2 k - (a k).val.2 i‖ ^ 2) +
            ‖∑ i : Fin 4, (a i).val.2 i‖ ^ 2)


set_option maxHeartbeats 1000000 in
theorem the_same_unit_ball_normal_zero_graph_has_its_actual_h1_estimate :
    ExpectedActualNormalZeroGraphH1 := by
  dsimp only [ExpectedActualNormalZeroGraphH1]
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨X, tr, hX, hClosed, hComplete, hUnique, hTrace, hDense, hGreen, hFlux, hMean, hCore⟩ :=
    OriginalUnitBallNormalZeroGraphHasItsActualSmoothCore.the_same_unit_ball_normal_zero_graph_has_its_actual_smooth_core
      (2 : ℝ≥0∞) (Or.inl rfl)
  refine ⟨X, tr, hX, hClosed, hComplete, hUnique, hTrace, hDense, hGreen, hFlux, hMean, hCore, ?_⟩
  intro a hZero
  obtain ⟨F, v, hF, hNormal, hv⟩ := hCore a hZero
  let u (i : Fin 4) := (a i).val.1
  let J (k i : Fin 4) := (a i).val.2 k
  let uₙ (n : ℕ) (i : Fin 4) := (v n i).val.1
  let Jₙ (n : ℕ) (k i : Fin 4) := (v n i).val.2 k
  have hSlots (i : Fin 4) : Tendsto (fun n => (v n i).val) atTop (nhds (a i).val) :=
    (continuous_subtype_val.tendsto (a i)).comp (hv.apply_nhds i)
  have hu : Tendsto uₙ atTop (nhds u) := tendsto_pi_nhds.mpr fun i =>
    (continuous_fst.tendsto (a i).val).comp (hSlots i)
  have hJ : Tendsto Jₙ atTop (nhds J) := tendsto_pi_nhds.mpr fun k =>
    tendsto_pi_nhds.mpr fun i =>
      (((continuous_apply k).comp continuous_snd).tendsto (a i).val).comp (hSlots i)
  refine
    OriginalNormalZeroAdjointBallHasItsActualH1Control.the_same_normal_zero_h1_bound_passes_to_its_actual_strong_graph_limit
      u J uₙ Jₙ F ?_ hu hJ
  intro n
  exact ⟨fun i => ⟨(hF n i).1, (hF n i).2.1, (hF n i).2.2.1⟩,
    fun k i => (hF n i).2.2.2 k, hNormal n⟩

#print axioms the_same_unit_ball_normal_zero_graph_has_its_actual_h1_estimate

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallNormalZeroGraphHasItsActualH1Estimate
