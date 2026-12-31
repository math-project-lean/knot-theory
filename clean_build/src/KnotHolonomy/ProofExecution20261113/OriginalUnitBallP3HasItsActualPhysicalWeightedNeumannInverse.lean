import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3HasItsActualCurvedNeumannInverse
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3CurvedNeumannMapHasItsActualSignedRows
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricConstructsItsActualWeightedNeumannTrace
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3HasItsActualWeightedMeanZeroDomain
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricSuppliesItsActualBracketNoFlux
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricSuppliesItsActualDensityAndConormalBounds
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricPreservesItsActualWeightedLpSlots
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3WeakJetsHaveTheirActualTraceExtension

noncomputable section

open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 300000
set_option maxSynthPendingDepth 4

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3HasItsActualPhysicalWeightedNeumannInverse

private abbrev BallModel := S4StereographicMetric.E4
private abbrev MetricMatrix := Matrix (Fin 4) (Fin 4) ℝ
private abbrev Adj := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel

private theorem unit_dilation_closed (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) (x : BallModel)
    (hx : x ∈ Metric.closedBall (0 : BallModel) 1) :
    r • x ∈ Metric.closedBall (0 : BallModel) 1 := by
  simp only [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_left hx hr).trans (by simpa only [mul_one] using hr₁)

private theorem metric_entry_derivatives_agree {G H : BallModel → MetricMatrix}
    (h : EqOn G H (Metric.closedBall (0 : BallModel) 1))
    {x : BallModel} (hx : x ∈ Metric.ball (0 : BallModel) 1) (i j k : Fin 4) :
    fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k) =
      fderiv ℝ (fun y => H y i j) x (S4StereographicMetric.basis k) := by
  have hLocal : (fun y => G y i j) =ᶠ[𝓝 x] fun y => H y i j := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact congrArg (fun M : MetricMatrix => M i j) (h (Metric.ball_subset_closedBall hy))
  exact congrArg (fun A : BallModel →L[ℝ] ℝ => A (S4StereographicMetric.basis k))
    (hLocal.fderiv_eq (𝕜 := ℝ))

private theorem metric_divergence_agrees {G H : BallModel → MetricMatrix}
    (h : EqOn G H (Metric.closedBall (0 : BallModel) 1))
    {x : BallModel} (hx : x ∈ Metric.ball (0 : BallModel) 1)
    (v : Fin 4 → Adj) (hess : Fin 4 → Fin 4 → Adj) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      ((fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis i)) • v j +
        G x i j • hess j i)) =
    ∑ i : Fin 4, ∑ j : Fin 4,
      ((fderiv ℝ (fun y => H y i j) x (S4StereographicMetric.basis i)) • v j +
        H x i j • hess j i) := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [metric_entry_derivatives_agree h hx i j i, h (Metric.ball_subset_closedBall hx)]

private theorem recover_normal_row (β : ℝ) (hβ : 0 < β)
    (u n : Fin 4 → ℝ) (G : MetricMatrix) (v : Fin 4 → Adj)
    (hNormal : ∀ j : Fin 4, (∑ i : Fin 4, u i * G i j) = β * n j) :
    β⁻¹ • (-(∑ i : Fin 4, ∑ j : Fin 4, (u i * G i j) • v j)) =
      -(∑ j : Fin 4, n j • v j) := by
  rw [Finset.sum_comm, smul_neg, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul, hNormal j, smul_smul, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]

private theorem same_smooth_limits {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T R : X →L[ℝ] Y)
    (h : ∀ a : X, ∃ aₙ : ℕ → X, Tendsto aₙ atTop (𝓝 a) ∧ ∀ n, T (aₙ n) = R (aₙ n)) :
    T = R := by
  apply ContinuousLinearMap.ext
  intro a
  obtain ⟨aₙ, hₙ, hEq⟩ := h a
  have hT : Tendsto (fun n => T (aₙ n)) atTop (𝓝 (T a)) := T.continuous.continuousAt.tendsto.comp hₙ
  have hR : Tendsto (fun n => R (aₙ n)) atTop (𝓝 (R a)) := R.continuous.continuousAt.tendsto.comp hₙ
  have hTR : (fun n => T (aₙ n)) = (fun n => R (aₙ n)) := funext hEq
  rw [← hTR] at hR
  exact tendsto_nhds_unique hT hR

private theorem inverse_across_continuous_equivalences
    {A D Ag Dg : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup Ag] [NormedSpace ℝ Ag]
    [NormedAddCommGroup Dg] [NormedSpace ℝ Dg]
    (S : A ≃L[ℝ] Ag) (M : Dg ≃L[ℝ] D) (L : A →L[ℝ] D) (J : D →L[ℝ] A)
    (hLJ : L.comp J = ContinuousLinearMap.id ℝ D)
    (hJL : J.comp L = ContinuousLinearMap.id ℝ A) :
    let Q := M.symm.toContinuousLinearMap.comp (L.comp S.symm.toContinuousLinearMap)
    let K := S.toContinuousLinearMap.comp (J.comp M.toContinuousLinearMap)
    Q.comp K = ContinuousLinearMap.id ℝ Dg ∧ K.comp Q = ContinuousLinearMap.id ℝ Ag := by
  dsimp only
  constructor
  · apply ContinuousLinearMap.ext
    intro y
    change M.symm (L (S.symm (S (J (M y))))) = y
    rw [S.symm_apply_apply]
    have h := DFunLike.congr_fun hLJ (M y)
    change L (J (M y)) = M y at h
    rw [h, M.symm_apply_apply]
  · apply ContinuousLinearMap.ext
    intro u
    change S (J (M (M.symm (L (S.symm u))))) = u
    rw [M.apply_symm_apply]
    have h := DFunLike.congr_fun hJL (S.symm u)
    change J (L (S.symm u)) = S.symm u at h
    rw [h, S.apply_symm_apply]

private def actualWeightedInverseSmallInputs :
  let E4 := S4StereographicMetric.E4
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let B := Metric.ball (0 : E4) 1
  let _C := Metric.closedBall (0 : E4) 1
  let S := ↥(Metric.sphere (0 : E4) 1)
  let μ := (volume : Measure E4).restrict B
  let σ : Measure S := (volume : Measure E4).toSphere
  let b := S4StereographicMetric.basis
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i)
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let U := Lp V 3 μ
  let B₀ := Lp V 3 σ
  let B₁ := Lp V 3 (σ.prod σ)
  let Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U))
  let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
  let _gap := fun (h : S → V) (q : S × S) =>
    ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
  let _weak := fun (f g : U) (i : Fin 4) =>
    ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, d ψ i x • f x ∂μ)
  let _agrees := fun (F : E4 → V) (a : U × (Fin 4 → U)) =>
    (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
    ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] (fun x : E4 => fderiv ℝ F x (b i))
  let _bracket := KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear
  (W : Submodule ℝ Jets) → (Trace : Submodule ℝ (B₀ × B₁)) →
  (X : Submodule ℝ (U × (Fin 4 → U))) → (X →L[ℝ] Trace) →
  ∀ (_ρ : E4 → ℝ) (β : S → ℝ) (_G : E4 → MetricMatrix) (_n : S → Fin 4 → ℝ) (μg : Measure E4) (_σg : Measure S),
    let weightedSphere := σ.withDensity (fun θ => ENNReal.ofReal (β θ))
    (Traceg : Submodule ℝ (Lp V 3 weightedSphere × Lp V 3 (weightedSphere.prod weightedSphere))) →
      Submodule ℝ W →
      Submodule ℝ (Lp V 3 μg × Traceg) →
      ℝ → ℝ → Prop := by
  intro E4 V B C S μ σ b d U B₀ B₁ Jets dS gap weak agrees bracket W Trace X tr ρ β G n μg σg _
    Traceg Wg Yg ε Cinv
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact (
                  ∀ (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μg),
                    (∀ j, (fun x : E4 => a₄ j x) =ᵐ[μg] fun x => (a j).val.1 x) →
                    (∑ j : Fin 4, ‖a₄ j‖) < ε →
                    let δg := fun x : E4 => -(ρ x)⁻¹ •
                      (∑ i : Fin 4, ∑ j : Fin 4,
                        ((d (fun y : E4 => G y i j) i x) • (a j).val.1 x + G x i j • (a j).val.2 i x))
                    let an := fun θ : S => ∑ j : Fin 4, n θ j • (tr (a j)).val.1 θ
                    δg =ᵐ[μg] 0 → an =ᵐ[σg] 0 →
                    ∃ (c : Fin 4 → Lp V 4 μ) (gradG : Wg →L[ℝ] (Fin 4 → X))
                      (Q : Wg →L[ℝ] Yg) (K : Yg →L[ℝ] Wg),
                      (∀ i, (fun x : E4 => c i x) =ᵐ[μ] fun x => ∑ j : Fin 4, G x i j • (a j).val.1 x) ∧
                      (∀ u : Wg, ∀ j, (gradG u j).val = (u.val.val.2.1 j, u.val.val.2.2 j)) ∧
                      Q.comp K = ContinuousLinearMap.id ℝ Yg ∧ K.comp Q = ContinuousLinearMap.id ℝ Wg ∧
                      (∀ y : Yg, ‖(K y).val.val‖ ≤ Cinv * ‖y.val‖) ∧
                      ∀ u : Wg,
                        ((fun x : E4 => (Q u).val.1 x) =ᵐ[μg]
                          fun x => (ρ x)⁻¹ •
                            ((∑ i : Fin 4, ∑ j : Fin 4,
                              ((d (fun y : E4 => G y i j) i x) • u.val.val.2.1 j x +
                                G x i j • u.val.val.2.2 j i x)) +
                              ∑ i : Fin 4, bracket (c i x) (u.val.val.2.1 i x))) ∧
                        ((fun θ : S => (Q u).val.2.val.1 θ) =ᵐ[σg]
                          fun θ => -(∑ j : Fin 4, n θ j • (tr (gradG u j)).val.1 θ))
  )

private def actualWeightedInverseForTrace :
  let E4 := S4StereographicMetric.E4
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let B := Metric.ball (0 : E4) 1
  let _C := Metric.closedBall (0 : E4) 1
  let S := ↥(Metric.sphere (0 : E4) 1)
  let μ := (volume : Measure E4).restrict B
  let σ : Measure S := (volume : Measure E4).toSphere
  let b := S4StereographicMetric.basis
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i)
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let U := Lp V 3 μ
  let B₀ := Lp V 3 σ
  let B₁ := Lp V 3 (σ.prod σ)
  let Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U))
  let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
  let _gap := fun (h : S → V) (q : S × S) =>
    ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
  let _weak := fun (f g : U) (i : Fin 4) =>
    ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, d ψ i x • f x ∂μ)
  let _agrees := fun (F : E4 → V) (a : U × (Fin 4 → U)) =>
    (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
    ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] (fun x : E4 => fderiv ℝ F x (b i))
  let _bracket := KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear
  (W : Submodule ℝ Jets) → (Trace : Submodule ℝ (B₀ × B₁)) →
  (X : Submodule ℝ (U × (Fin 4 → U))) → (X →L[ℝ] Trace) →
  ∀ (_ρ : E4 → ℝ) (β : S → ℝ) (_G : E4 → MetricMatrix) (_n : S → Fin 4 → ℝ),
    let weightedSphere := σ.withDensity (fun θ => ENNReal.ofReal (β θ))
    Submodule ℝ (Lp V 3 weightedSphere × Lp V 3 (weightedSphere.prod weightedSphere)) →
      (W →L[ℝ] V) → Prop := by
  intro E4 V B C S μ σ b d U B₀ B₁ Jets dS gap weak agrees bracket W Trace X tr ρ β G n _
    Traceg avgG
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact (fun (μg : Measure E4) (σg : Measure S) =>
              let Dg := Lp V 3 μg × Traceg
              ∃ defectg : Dg →L[ℝ] V,
                (∀ y : Dg, defectg y = (∫ x : E4, y.1 x ∂μg) + (∫ θ : S, y.2.val.1 θ ∂σg)) ∧
                let Wg := LinearMap.ker avgG.toLinearMap
                let Yg := LinearMap.ker defectg.toLinearMap
                IsClosed (Wg : Set W) ∧ IsClosed (Yg : Set Dg) ∧
                ∃ (ε Cinv : ℝ), 0 < ε ∧ 0 ≤ Cinv ∧
                  actualWeightedInverseSmallInputs W Trace X tr ρ β G n μg σg Traceg Wg Yg ε Cinv
  ) (μ.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (σ.withDensity (fun θ => ENNReal.ofReal (β θ)))

private def actualWeightedInverseAtMetric :
  let E4 := S4StereographicMetric.E4
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let B := Metric.ball (0 : E4) 1
  let _C := Metric.closedBall (0 : E4) 1
  let S := ↥(Metric.sphere (0 : E4) 1)
  let μ := (volume : Measure E4).restrict B
  let σ : Measure S := (volume : Measure E4).toSphere
  let b := S4StereographicMetric.basis
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i)
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let U := Lp V 3 μ
  let B₀ := Lp V 3 σ
  let B₁ := Lp V 3 (σ.prod σ)
  let Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U))
  let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
  let _gap := fun (h : S → V) (q : S × S) =>
    ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
  let _weak := fun (f g : U) (i : Fin 4) =>
    ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, d ψ i x • f x ∂μ)
  let _agrees := fun (F : E4 → V) (a : U × (Fin 4 → U)) =>
    (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
    ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] (fun x : E4 => fderiv ℝ F x (b i))
  let _bracket := KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear
  (W : Submodule ℝ Jets) → (Trace : Submodule ℝ (B₀ × B₁)) →
  (X : Submodule ℝ (U × (Fin 4 → U))) → (X →L[ℝ] Trace) →
  (E4 → ℝ) → (S → ℝ) → (E4 → MetricMatrix) → (S → Fin 4 → ℝ) → Prop := by
  intro E4 V B C S μ σ b d U B₀ B₁ Jets dS gap weak agrees bracket W Trace X tr ρ β G n
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact (
            let μg := μ.withDensity (fun x => ENNReal.ofReal (ρ x))
            let σg := σ.withDensity (fun x => ENNReal.ofReal (β x))
            let B₀g := Lp V 3 σg
            let B₁g := Lp V 3 (σg.prod σg)
            (∀ u : W,
              MemLp (fun x : E4 => u.val.1 x) 3 μg ∧
              (∀ i : Fin 4, MemLp (fun x : E4 => u.val.2.1 i x) 3 μg) ∧
              ∀ i j : Fin 4, MemLp (fun x : E4 => u.val.2.2 i j x) 3 μg) ∧
            ∃ (Traceg : Submodule ℝ (B₀g × B₁g)) (avgG : W →L[ℝ] V),
              (Traceg : Set (B₀g × B₁g)) =
                {a | (fun q : S × S => a.2 q) =ᵐ[σg.prod σg] gap (fun θ : S => a.1 θ)} ∧
              IsClosed (Traceg : Set (B₀g × B₁g)) ∧ CompleteSpace Traceg ∧
              (∀ u : W, avgG u = ((μg Set.univ).toReal)⁻¹ • (∫ x : E4, u.val.1 x ∂μg)) ∧
              actualWeightedInverseForTrace W Trace X tr ρ β G n Traceg avgG
  )

private def actualWeightedInverseTail :
  let E4 := S4StereographicMetric.E4
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let B := Metric.ball (0 : E4) 1
  let _C := Metric.closedBall (0 : E4) 1
  let S := ↥(Metric.sphere (0 : E4) 1)
  let μ := (volume : Measure E4).restrict B
  let σ : Measure S := (volume : Measure E4).toSphere
  let b := S4StereographicMetric.basis
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i)
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let U := Lp V 3 μ
  let B₀ := Lp V 3 σ
  let B₁ := Lp V 3 (σ.prod σ)
  let Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U))
  let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
  let _gap := fun (h : S → V) (q : S × S) =>
    ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
  let _weak := fun (f g : U) (i : Fin 4) =>
    ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, d ψ i x • f x ∂μ)
  let _agrees := fun (F : E4 → V) (a : U × (Fin 4 → U)) =>
    (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
    ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] (fun x : E4 => fderiv ℝ F x (b i))
  let _bracket := KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear
  (W : Submodule ℝ Jets) → (Trace : Submodule ℝ (B₀ × B₁)) →
  (X : Submodule ℝ (U × (Fin 4 → U))) → (X →L[ℝ] Trace) → Prop := by
  intro E4 V B C S μ σ b d U B₀ B₁ Jets dS gap weak agrees bracket W Trace X tr
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact (
      ∀ g : E4 → Matrix (Fin 4) (Fin 4) ℝ,
        (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) → (∀ x ∈ C, (g x).PosDef) → g 0 = 1 →
        ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
        ∀ r : ℝ, 0 < r → r ≤ r₀ →
          let gᵣ := fun x : E4 => g (r • x)
          ∃ (ρ : E4 → ℝ) (β : S → ℝ) (G : E4 → Matrix (Fin 4) (Fin 4) ℝ) (n : S → Fin 4 → ℝ),
            ContDiff ℝ ∞ ρ ∧ Measurable β ∧ (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) ∧
            (∀ x ∈ C, 0 < ρ x ∧ ρ x = Real.sqrt (gᵣ x).det ∧ G x = ρ x • (gᵣ x)⁻¹) ∧
            (∀ θ : S,
              let x : E4 := θ
              let u := fun i : Fin 4 => x i
              let s := Real.sqrt (dotProduct u (((gᵣ x)⁻¹).mulVec u))
              0 < β θ ∧ β θ = ρ x * s ∧ n θ = s⁻¹ • ((gᵣ x)⁻¹).mulVec u ∧
              ∀ j : Fin 4, ∑ i : Fin 4, u i * G x i j = β θ * n θ j) ∧
            actualWeightedInverseAtMetric W Trace X tr ρ β G n
  )

theorem the_same_unit_ball_p3_has_its_actual_physical_weighted_neumann_inverse :
  let E4 := S4StereographicMetric.E4
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let B := Metric.ball (0 : E4) 1
  let C := Metric.closedBall (0 : E4) 1
  let S := ↥(Metric.sphere (0 : E4) 1)
  let μ := (volume : Measure E4).restrict B
  let σ : Measure S := (volume : Measure E4).toSphere
  let b := S4StereographicMetric.basis
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i)
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let U := Lp V 3 μ
  let B₀ := Lp V 3 σ
  let B₁ := Lp V 3 (σ.prod σ)
  let Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U))
  let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
  let gap := fun (h : S → V) (q : S × S) =>
    ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
  let weak := fun (f g : U) (i : Fin 4) =>
    ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, d ψ i x • f x ∂μ)
  let agrees := fun (F : E4 → V) (a : U × (Fin 4 → U)) =>
    (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
    ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] (fun x : E4 => fderiv ℝ F x (b i))
  let bracket := KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear
  ∃ (W : Submodule ℝ Jets) (Trace : Submodule ℝ (B₀ × B₁)) (X : Submodule ℝ (U × (Fin 4 → U))),
    (W : Set Jets) = {a | (∀ i, weak a.1 (a.2.1 i) i) ∧ (∀ i j, weak (a.2.1 i) (a.2.2 i j) j)} ∧
    (Trace : Set (B₀ × B₁)) =
      {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun θ : S => a.1 θ)} ∧
    (X : Set (U × (Fin 4 → U))) = {a | ∀ i, weak a.1 (a.2 i) i} ∧
    IsClosed (W : Set Jets) ∧ IsClosed (Trace : Set (B₀ × B₁)) ∧ CompleteSpace W ∧ CompleteSpace Trace ∧
    ∃ tr : X →L[ℝ] Trace,
      (∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F → agrees F a.val →
        ((fun θ : S => (tr a).val.1 θ) =ᵐ[σ] fun θ => F (θ : E4)) ∧
        ((fun q : S × S => (tr a).val.2 q) =ᵐ[σ.prod σ] gap (fun θ : S => F (θ : E4)))) ∧
      ∀ g : E4 → Matrix (Fin 4) (Fin 4) ℝ,
        (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) → (∀ x ∈ C, (g x).PosDef) → g 0 = 1 →
        ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
        ∀ r : ℝ, 0 < r → r ≤ r₀ →
          let gᵣ := fun x : E4 => g (r • x)
          ∃ (ρ : E4 → ℝ) (β : S → ℝ) (G : E4 → Matrix (Fin 4) (Fin 4) ℝ) (n : S → Fin 4 → ℝ),
            ContDiff ℝ ∞ ρ ∧ Measurable β ∧ (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) ∧
            (∀ x ∈ C, 0 < ρ x ∧ ρ x = Real.sqrt (gᵣ x).det ∧ G x = ρ x • (gᵣ x)⁻¹) ∧
            (∀ θ : S,
              let x : E4 := θ
              let u := fun i : Fin 4 => x i
              let s := Real.sqrt (dotProduct u (((gᵣ x)⁻¹).mulVec u))
              0 < β θ ∧ β θ = ρ x * s ∧ n θ = s⁻¹ • ((gᵣ x)⁻¹).mulVec u ∧
              ∀ j : Fin 4, ∑ i : Fin 4, u i * G x i j = β θ * n θ j) ∧
            let μg := μ.withDensity (fun x => ENNReal.ofReal (ρ x))
            let σg := σ.withDensity (fun x => ENNReal.ofReal (β x))
            let B₀g := Lp V 3 σg
            let B₁g := Lp V 3 (σg.prod σg)
            (∀ u : W,
              MemLp (fun x : E4 => u.val.1 x) 3 μg ∧
              (∀ i : Fin 4, MemLp (fun x : E4 => u.val.2.1 i x) 3 μg) ∧
              ∀ i j : Fin 4, MemLp (fun x : E4 => u.val.2.2 i j x) 3 μg) ∧
            ∃ (Traceg : Submodule ℝ (B₀g × B₁g)) (avgG : W →L[ℝ] V),
              (Traceg : Set (B₀g × B₁g)) =
                {a | (fun q : S × S => a.2 q) =ᵐ[σg.prod σg] gap (fun θ : S => a.1 θ)} ∧
              IsClosed (Traceg : Set (B₀g × B₁g)) ∧ CompleteSpace Traceg ∧
              (∀ u : W, avgG u = ((μg Set.univ).toReal)⁻¹ • (∫ x : E4, u.val.1 x ∂μg)) ∧
              let Dg := Lp V 3 μg × Traceg
              ∃ defectg : Dg →L[ℝ] V,
                (∀ y : Dg, defectg y = (∫ x : E4, y.1 x ∂μg) + (∫ θ : S, y.2.val.1 θ ∂σg)) ∧
                let Wg := LinearMap.ker avgG.toLinearMap
                let Yg := LinearMap.ker defectg.toLinearMap
                IsClosed (Wg : Set W) ∧ IsClosed (Yg : Set Dg) ∧
                ∃ (ε Cinv : ℝ), 0 < ε ∧ 0 ≤ Cinv ∧
                  ∀ (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μg),
                    (∀ j, (fun x : E4 => a₄ j x) =ᵐ[μg] fun x => (a j).val.1 x) →
                    (∑ j : Fin 4, ‖a₄ j‖) < ε →
                    let δg := fun x : E4 => -(ρ x)⁻¹ •
                      (∑ i : Fin 4, ∑ j : Fin 4,
                        ((d (fun y : E4 => G y i j) i x) • (a j).val.1 x + G x i j • (a j).val.2 i x))
                    let an := fun θ : S => ∑ j : Fin 4, n θ j • (tr (a j)).val.1 θ
                    δg =ᵐ[μg] 0 → an =ᵐ[σg] 0 →
                    ∃ (c : Fin 4 → Lp V 4 μ) (gradG : Wg →L[ℝ] (Fin 4 → X))
                      (Q : Wg →L[ℝ] Yg) (K : Yg →L[ℝ] Wg),
                      (∀ i, (fun x : E4 => c i x) =ᵐ[μ] fun x => ∑ j : Fin 4, G x i j • (a j).val.1 x) ∧
                      (∀ u : Wg, ∀ j, (gradG u j).val = (u.val.val.2.1 j, u.val.val.2.2 j)) ∧
                      Q.comp K = ContinuousLinearMap.id ℝ Yg ∧ K.comp Q = ContinuousLinearMap.id ℝ Wg ∧
                      (∀ y : Yg, ‖(K y).val.val‖ ≤ Cinv * ‖y.val‖) ∧
                      ∀ u : Wg,
                        ((fun x : E4 => (Q u).val.1 x) =ᵐ[μg]
                          fun x => (ρ x)⁻¹ •
                            ((∑ i : Fin 4, ∑ j : Fin 4,
                              ((d (fun y : E4 => G y i j) i x) • u.val.val.2.1 j x +
                                G x i j • u.val.val.2.2 j i x)) +
                              ∑ i : Fin 4, bracket (c i x) (u.val.val.2.1 i x))) ∧
                        ((fun θ : S => (Q u).val.2.val.1 θ) =ᵐ[σg]
                          fun θ => -(∑ j : Fin 4, n θ j • (tr (gradG u j)).val.1 θ)) := by
  intro E4 V B C S μ σ b d U B₀ B₁ Jets dS gap weak agrees bracket
  let : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  change
    ∃ (W : Submodule ℝ Jets) (Trace : Submodule ℝ (B₀ × B₁)) (X : Submodule ℝ (U × (Fin 4 → U))),
      (W : Set Jets) = {a | (∀ i, weak a.1 (a.2.1 i) i) ∧ (∀ i j, weak (a.2.1 i) (a.2.2 i j) j)} ∧
      (Trace : Set (B₀ × B₁)) =
        {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun θ : S => a.1 θ)} ∧
      (X : Set (U × (Fin 4 → U))) = {a | ∀ i, weak a.1 (a.2 i) i} ∧
      IsClosed (W : Set Jets) ∧ IsClosed (Trace : Set (B₀ × B₁)) ∧ CompleteSpace W ∧ CompleteSpace Trace ∧
      ∃ tr : X →L[ℝ] Trace,
        (∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F → agrees F a.val →
          ((fun θ : S => (tr a).val.1 θ) =ᵐ[σ] fun θ => F (θ : E4)) ∧
          ((fun q : S × S => (tr a).val.2 q) =ᵐ[σ.prod σ] gap (fun θ : S => F (θ : E4)))) ∧
        actualWeightedInverseTail W Trace X tr
  let weakPair := fun (a : U × (Fin 4 → U)) =>
    ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) = -(∫ x : E4, d ψ i x • a.1 x ∂μ)
  have hReorder (a : U × (Fin 4 → U)) : weakPair a ↔ ∀ i : Fin 4, weak a.1 (a.2 i) i := by
    constructor
    · intro h i ψ hs hc ht
      exact h ψ hs hc ht i
    · intro h ψ hs hc ht i
      exact h i ψ hs hc ht
  have hCurved :=
    OriginalUnitBallP3HasItsActualCurvedNeumannInverse.the_same_unit_ball_p3_has_its_actual_curved_neumann_inverse
  dsimp only at hCurved
  obtain ⟨hVolume, _, _, _, _, _, _, _, _, _, _, _, _, _, hScalar⟩ := hCurved
  obtain ⟨_, _, _, _, _, _, hEstimate⟩ := hScalar
  obtain ⟨Ap, hAp, _, _, hLiftPackage⟩ := hEstimate
  obtain ⟨_, _, _, hWeakPackage⟩ := hLiftPackage
  obtain ⟨Trace, W, hTraceRaw, hW, hClosedTrace, hClosedW, hCompleteTrace,
    hCompleteW, _, hMapPackage⟩ := hWeakPackage
  obtain ⟨defect, avg, lap, hDefect, hAvg, hLap, _, _, _, _, hInversePackage⟩ := hMapPackage
  obtain ⟨_, _, _, _, hForwardPackage⟩ := hInversePackage
  obtain ⟨L, hLBulk, hLGreen, _, _, hBracketPackage⟩ := hForwardPackage
  obtain ⟨_, _, εflat, hεflat, X, hXPair, hTrPackage⟩ := hBracketPackage
  have hX : (X : Set (U × (Fin 4 → U))) = {a | ∀ i, weak a.1 (a.2 i) i} :=
    hXPair.trans (Set.ext hReorder)
  have hWPair : (W : Set Jets) = {a | weakPair (a.1, a.2.1) ∧
      ∀ i : Fin 4, weakPair (a.2.1 i, a.2.2 i)} := by
    rw [hW]
    apply Set.ext
    intro a
    exact and_congr (hReorder (a.1, a.2.1)).symm
      (forall_congr' fun i => (hReorder (a.2.1 i, a.2.2 i)).symm)
  obtain ⟨tr, _, _, _, _, hTrCore, _, _, hGradient⟩ := hTrPackage
  have hExponent : ((3 : ℝ) + 2) / 3 = 5 / 3 := by norm_num
  have hTrace : (Trace : Set (B₀ × B₁)) =
      {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun θ : S => a.1 θ)} := by
    simpa only [hExponent, gap, dS] using hTraceRaw
  have hTrSmooth (F : E4 → V) (a : X) (hs : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
      (ha : agrees F a.val) :
      ((fun θ : S => (tr a).val.1 θ) =ᵐ[σ] fun θ => F (θ : E4)) ∧
      ((fun q : S × S => (tr a).val.2 q) =ᵐ[σ.prod σ] gap (fun θ : S => F (θ : E4))) := by
    have hSmooth := hTrCore F a hs hc ha
    refine ⟨hSmooth.1, ?_⟩
    filter_upwards [hSmooth.2] with q hq
    change (tr a).val.2 q =
      ((dS q.1 q.2) ^ (((3 : ℝ) + 2) / 3))⁻¹ • (F (q.2 : E4) - F (q.1 : E4)) at hq
    rw [hExponent] at hq
    exact hq
  obtain ⟨grad, _, hGrad, hDilation⟩ := hGradient
  let Wa := LinearMap.ker avg.toLinearMap
  let Ya := LinearMap.ker defect.toLinearMap
  have hSignedFlux :=
    OriginalUnitBallMetricSuppliesItsActualBracketNoFlux.the_same_unit_ball_metric_supplies_its_actual_bracket_no_flux Trace hTrace hCompleteTrace
  obtain ⟨Xflux, hXflux, trFlux, _, _, _, _, hTrFluxSmooth, _, hFlux⟩ := hSignedFlux
  have hXfluxEq : Xflux = X := SetLike.coe_injective (hXflux.trans hXPair.symm)
  subst Xflux
  have hReference :=
    OriginalUnitBallP3WeakJetsHaveTheirActualTraceExtension.the_same_unit_ball_p3_weak_jets_have_their_actual_trace_extension Trace hTrace hCompleteTrace
  obtain ⟨Xref, hXref, _, _, _, _, _, _, hApprox, _⟩ := hReference
  have hXrefEq : Xref = X := SetLike.coe_injective (hXref.trans hXPair.symm)
  subst Xref
  have hTraceEq : trFlux = tr := by
    apply same_smooth_limits
    intro a
    obtain ⟨F, v, hSmooth, hConv, _⟩ := hApprox a
    refine ⟨v, hConv, ?_⟩
    intro k
    obtain ⟨hC, hComp, hAgrees⟩ := hSmooth k
    have hFlat := hTrSmooth (F k) (v k) hC hComp hAgrees
    have hWeighted := hTrFluxSmooth (F k) (v k) hC hComp hAgrees
    apply Subtype.ext
    apply Prod.ext
    · exact Lp.ext (hWeighted.1.trans hFlat.1.symm)
    · exact Lp.ext (hWeighted.2.trans hFlat.2.symm)
  subst trFlux
  refine ⟨W, Trace, X, ?_⟩
  constructor
  · exact hW
  constructor
  · exact hTrace
  constructor
  · exact hX
  constructor
  · exact hClosedW
  constructor
  · exact hClosedTrace
  constructor
  · exact hCompleteW
  constructor
  · exact hCompleteTrace
  refine ⟨tr, ?_, ?_⟩
  · exact hTrSmooth
  unfold actualWeightedInverseTail
  intro g hg hPos hOrigin
  obtain ⟨ρbase, Gbase, _, hGbaseSmooth, hBase, _, r₀, hr₀, hr₀₁, hDefectDilation⟩ :=
    hDilation g hg hPos hOrigin
  refine ⟨r₀, hr₀, hr₀₁, ?_⟩
  intro r hr hrBound gᵣ
  have hr₁ : r ≤ 1 := hrBound.trans hr₀₁
  have hScale : ContDiff ℝ ∞ (fun x : E4 => r • x) := contDiff_id.const_smul r
  have hScaledSmooth (i j : Fin 4) : ContDiff ℝ ∞ (fun x : E4 => gᵣ x i j) :=
    (hg i j).comp hScale
  have hScaledPos (x : E4) (hx : x ∈ C) : (gᵣ x).PosDef :=
    hPos (r • x) (unit_dilation_closed r hr.le hr₁ x hx)
  obtain ⟨ρ, β, G, n, mρ, Mρ, mβ, Mβ, Lβ, iK, _, _, hρSmooth, hβ, hGSmooth,
    hb, hPhysical, hN, hLip, hKernel, _, _⟩ :=
    OriginalUnitBallMetricSuppliesItsActualDensityAndConormalBounds.the_same_unit_ball_metric_supplies_its_actual_density_and_conormal_bounds gᵣ hScaledSmooth hScaledPos
  obtain ⟨hmρ, hMρ, hmβ, hMβ, hLβ, hiK, _, _⟩ := hb
  let Gflat := fun x : E4 => Gbase (r • x)
  have hGflatSmooth (i j : Fin 4) : ContDiff ℝ ∞ (fun x : E4 => Gflat x i j) :=
    (hGbaseSmooth i j).comp hScale
  have hGflat : EqOn Gflat G C := by
    intro x hx
    have hAt := hBase (r • x) (unit_dilation_closed r hr.le hr₁ x hx)
    calc
      Gflat x = ρbase (r • x) • (gᵣ x)⁻¹ := hAt.2.2
      _ = Real.sqrt (gᵣ x).det • (gᵣ x)⁻¹ := by rw [hAt.1]
      _ = ρ x • (gᵣ x)⁻¹ := by rw [(hPhysical x hx).1]
      _ = G x := (hPhysical x hx).2.1.symm
  have hNExact (θ : S) :
      let x : E4 := θ
      let u := fun i : Fin 4 => x i
      let s := Real.sqrt (dotProduct u (((gᵣ x)⁻¹).mulVec u))
      0 < β θ ∧ β θ = ρ x * s ∧ n θ = s⁻¹ • ((gᵣ x)⁻¹).mulVec u ∧
        ∀ j : Fin 4, ∑ i : Fin 4, u i * G x i j = β θ * n θ j := by
    dsimp only
    have h := hN θ
    exact ⟨hmβ.trans_le h.2.2.1, h.1, h.2.1, h.2.2.2.2.2.2.2⟩
  refine ⟨ρ, β, G, n, ?_⟩
  refine ⟨hρSmooth, hβ, hGSmooth, ?_, hNExact, ?_⟩
  · intro x hx
    have h := hPhysical x hx
    exact ⟨hmρ.trans_le h.2.2.1, h.1, h.2.1⟩
  unfold actualWeightedInverseAtMetric
  intro μg σg B₀g B₁g
  have hBallAE : ∀ᵐ x ∂μ, x ∈ B := ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hρBounds : ∀ᵐ x ∂μ, mρ ≤ ρ x ∧ ρ x ≤ Mρ := by
    filter_upwards [hBallAE] with x hx
    exact (hPhysical x (Metric.ball_subset_closedBall hx)).2.2
  have hβBounds (θ : S) : mβ ≤ β θ ∧ β θ ≤ Mβ :=
    ⟨(hN θ).2.2.1, (hN θ).2.2.2.1⟩
  have hρM : Measurable ρ := hρSmooth.continuous.measurable
  have hμTo : μg ≪ μ := withDensity_absolutelyContinuous _ _
  have hσTo : σg ≪ σ := withDensity_absolutelyContinuous _ _
  have hμFrom : μ ≪ μg := by
    apply withDensity_absolutelyContinuous' (hρM.ennreal_ofReal.aemeasurable)
    filter_upwards [hρBounds] with x hx
    exact (ENNReal.ofReal_pos.mpr (hmρ.trans_le hx.1)).ne'
  have hσFrom : σ ≪ σg := by
    apply withDensity_absolutelyContinuous' (hβ.ennreal_ofReal.aemeasurable)
    exact ae_of_all _ (fun θ => (ENNReal.ofReal_pos.mpr (hmβ.trans_le (hβBounds θ).1)).ne')
  have hLp :=
    OriginalUnitBallMetricPreservesItsActualWeightedLpSlots.the_same_unit_ball_metric_preserves_its_actual_weighted_lp_slots
      V ρ β mρ Mρ mβ Mβ hρM hβ hmρ hmβ hMρ hMβ hρBounds hβBounds
  obtain ⟨_, bulk, _, _, _, hBulkBack, _, _, _, _, _, _, _, _, _, _, hLpFour, _⟩ := hLp
  obtain ⟨bulk₄, hBulkFour, _, _⟩ := hLpFour
  have hMemWeighted (f : U) : MemLp (fun x : E4 => f x) 3 μg :=
    (memLp_congr_ae (hBulkBack f)).mp (Lp.memLp (bulk.symm f))
  refine ⟨fun a => ⟨hMemWeighted a.val.1, fun i => hMemWeighted (a.val.2.1 i),
    fun i j => hMemWeighted (a.val.2.2 i j)⟩, ?_⟩
  obtain ⟨Traceg, hTraceg, hTracegClosed, hTracegComplete, _, _, _, hDataTransfer⟩ :=
    OriginalUnitBallMetricConstructsItsActualWeightedNeumannTrace.the_same_unit_ball_metric_constructs_its_actual_weighted_neumann_trace
      V ρ β mρ Mρ mβ Mβ Lβ iK hρM hβ hmρ hmβ hMρ hMβ hLβ hiK hρBounds hβBounds
      hLip hKernel Trace hTrace hClosedTrace
  obtain ⟨M, defectg, _, hDefectg, _, hPhysicalData, _, _, hYgClosed, carry, _, hCarryBack⟩ :=
    hDataTransfer defect hDefect
  have hMean :=
    OriginalUnitBallP3HasItsActualWeightedMeanZeroDomain.the_same_unit_ball_p3_has_its_actual_weighted_mean_zero_domain
      W avg hW hAvg ρ mρ Mρ hρM hmρ hMρ hρBounds
  obtain ⟨_, _, _, avgG, hMeanFields⟩ := hMean
  obtain ⟨_, hAvgG, _, hWgClosed, Sg, _, _, _, hSgBackJets⟩ := hMeanFields
  refine ⟨Traceg, avgG, ?_⟩
  constructor
  · exact hTraceg
  constructor
  · exact hTracegClosed
  constructor
  · exact hTracegComplete
  constructor
  · exact hAvgG
  unfold actualWeightedInverseForTrace
  refine ⟨defectg, hDefectg, ?_⟩
  let Wg := LinearMap.ker avgG.toLinearMap
  let Yg := LinearMap.ker defectg.toLinearMap
  constructor
  · exact hWgClosed
  constructor
  · exact hYgClosed
  obtain ⟨ρFlux, _, GFlux, nFlux, m₀, _, multiply, hPhysicalFlux, hNFlux, hFluxNonneg,
    _, _, hMultiply, hCoulomb⟩ := hFlux gᵣ hScaledSmooth hScaledPos
  have hρFlux : EqOn ρFlux ρ C := fun x hx => (hPhysicalFlux x hx).2.1.trans (hPhysical x hx).1.symm
  have hGFlux : EqOn GFlux G C := by
    intro x hx
    calc
      GFlux x = ρFlux x • (gᵣ x)⁻¹ := (hPhysicalFlux x hx).2.2
      _ = ρ x • (gᵣ x)⁻¹ := congrArg (fun v : ℝ => v • (gᵣ x)⁻¹) (hρFlux hx)
      _ = G x := (hPhysical x hx).2.1.symm
  have hnFlux (θ : S) : nFlux θ = n θ := (hNFlux θ).2.2.1.trans (hN θ).2.1.symm
  let scale : ℝ := 4 * m₀ * ‖bulk₄.toContinuousLinearMap‖
  have hScaleNonneg : 0 ≤ scale := mul_nonneg (mul_nonneg (by norm_num) hFluxNonneg.1) (norm_nonneg _)
  have hScalePositive : 0 < scale + 1 := by linarith only [hScaleNonneg]
  let ε := εflat / (scale + 1)
  let Γ : ℝ := 2 * (2 * (3 * (Module.finrank ℝ V : ℝ) * Ap))
  have hΓ : 0 ≤ Γ := by
    dsimp [Γ]
    positivity
  let Cinv := ‖Sg.toContinuousLinearMap‖ * Γ * ‖carry.toContinuousLinearMap‖
  refine ⟨ε, Cinv, ?_⟩
  constructor
  · exact div_pos hεflat hScalePositive
  constructor
  · exact mul_nonneg (mul_nonneg (norm_nonneg _) hΓ) (norm_nonneg _)
  unfold actualWeightedInverseSmallInputs
  intro a a₄ hMatch hSmall δg an hδ ha
  let a₄flat : Fin 4 → Lp V 4 μ := fun j => bulk₄ (a₄ j)
  have hFlatMatch (j : Fin 4) :
      (fun x : E4 => a₄flat j x) =ᵐ[μ] fun x => (a j).val.1 x :=
    (hBulkFour (a₄ j)).trans (hμFrom.ae_eq (hMatch j))
  have hFlatδ : (fun x : E4 => -(ρFlux x)⁻¹ •
      (∑ i : Fin 4, ∑ j : Fin 4, ((d (fun y : E4 => GFlux y i j) i x) • (a j).val.1 x +
        GFlux x i j • (a j).val.2 i x))) =ᵐ[μ] 0 := by
    have hδμ := hμFrom.ae_eq hδ
    filter_upwards [hBallAE, hδμ] with x hx hδx
    have hxC : x ∈ C := Metric.ball_subset_closedBall hx
    change δg x = 0 at hδx
    change -(ρFlux x)⁻¹ •
      (∑ i : Fin 4, ∑ j : Fin 4, ((d (fun y : E4 => GFlux y i j) i x) • (a j).val.1 x +
        GFlux x i j • (a j).val.2 i x)) = 0
    have hDivergence := metric_divergence_agrees hGFlux hx
      (fun j => (a j).val.1 x) (fun j i => (a j).val.2 i x)
    calc
      _ = δg x := by
        dsimp only [δg, d]
        rw [hρFlux hxC, hDivergence]
      _ = 0 := hδx
  have hFlatNormal : (fun θ : S => ∑ j : Fin 4, nFlux θ j • (tr (a j)).val.1 θ) =ᵐ[σ] 0 := by
    have haσ := hσFrom.ae_eq ha
    filter_upwards [haσ] with θ hθ
    change an θ = 0 at hθ
    change (∑ j : Fin 4, nFlux θ j • (tr (a j)).val.1 θ) = 0
    rw [hnFlux θ]
    exact hθ
  have hColumnMatch := hCoulomb a a₄flat hFlatMatch
  have hColumnDiv := hColumnMatch hFlatδ
  have hColumnFields := hColumnDiv hFlatNormal
  let c := hColumnFields.choose
  have hCValues := hColumnFields.choose_spec.1
  have hCBound := hColumnFields.choose_spec.2.2.1
  have hNoFlux := hColumnFields.choose_spec.2.2.2.2.2
  have hCExact (i : Fin 4) : (fun x : E4 => c i x) =ᵐ[μ]
      fun x => ∑ j : Fin 4, G x i j • (a j).val.1 x := by
    have hC := (hCValues i).trans ((hMultiply a i).1)
    filter_upwards [hBallAE, hC] with x hx h
    exact h.trans (congrArg
      (fun Gx : MetricMatrix => ∑ j : Fin 4, Gx i j • (a j).val.1 x)
      (hGFlux (Metric.ball_subset_closedBall hx)))
  have hFlatBound : (∑ j : Fin 4, ‖a₄flat j‖) ≤
      ‖bulk₄.toContinuousLinearMap‖ * (∑ j : Fin 4, ‖a₄ j‖) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => bulk₄.toContinuousLinearMap.le_opNorm (a₄ j))
  have hWeightedBudget : (∑ j : Fin 4, ‖a₄ j‖) * (scale + 1) < εflat :=
    (lt_div_iff₀ hScalePositive).1 hSmall
  have hCSmall : (∑ i : Fin 4, ‖c i‖) < εflat := by
    calc
      _ ≤ 4 * m₀ * (∑ j : Fin 4, ‖a₄flat j‖) := hCBound
      _ ≤ 4 * m₀ * (‖bulk₄.toContinuousLinearMap‖ * (∑ j : Fin 4, ‖a₄ j‖)) :=
        mul_le_mul_of_nonneg_left hFlatBound (mul_nonneg (by norm_num) hFluxNonneg.1)
      _ = scale * (∑ j : Fin 4, ‖a₄ j‖) := by rw [← mul_assoc]
      _ ≤ (scale + 1) * (∑ j : Fin 4, ‖a₄ j‖) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      _ = (∑ j : Fin 4, ‖a₄ j‖) * (scale + 1) := mul_comm _ _
      _ < εflat := hWeightedBudget
  have hMetric := hDefectDilation r hr hrBound
  let E := hMetric.choose
  have hE := hMetric.choose_spec.2.1
  have hBracketMap := hMetric.choose_spec.2.2
  have hPerturbation := hBracketMap c hNoFlux
  let Pa := hPerturbation.choose
  have hPa := hPerturbation.choose_spec.1
  have hBracketResult := hPerturbation.choose_spec.2.2 hCSmall
  have hCurvedInverses := hBracketResult.choose_spec.choose_spec.2.2.2.2.2.2.2
  let Jg := hCurvedInverses.choose_spec.choose
  have hCurvedFields := hCurvedInverses.choose_spec.choose_spec
  have hJgBound := hCurvedFields.2.2.2.1
  have hLJg := hCurvedFields.2.2.2.2.1
  have hJgL := hCurvedFields.2.2.2.2.2
  have hPaSigned (u : Wa) :
      ((fun x : E4 => (Pa u).val.1 x) =ᵐ[μ]
        fun x => ∑ i : Fin 4, bracket (c i x) (u.val.val.2.1 i x)) ∧
      (Pa u).val.2 = 0 := (hPa u).2.2.2
  have hEFlat (u : Wa) := (hE u).1
  have hESphere (u : Wa) := (hE u).2.1
  have hFlatRows :=
    OriginalUnitBallP3CurvedNeumannMapHasItsActualSignedRows.the_same_unit_ball_p3_curved_neumann_map_has_its_actual_signed_rows
      Trace W hTrace hCompleteTrace hWPair avg defect hDefect X tr grad hXPair
      (fun F a hs hc ha => (hTrSmooth F a hs hc ha).1) hGrad L
      (fun u => (hLBulk u).trans (hLap u.val)) hLGreen
  have hSignedRows := hFlatRows Gflat hGflatSmooth E Pa c hPaSigned
    (fun u => ⟨hEFlat u, hESphere u⟩)
  let Ltot : Wa →L[ℝ] Ya := L + Pa + E
  let gradG : Wg →L[ℝ] (Fin 4 → X) := grad.comp Sg.symm.toContinuousLinearMap
  let Q : Wg →L[ℝ] Yg := carry.symm.toContinuousLinearMap.comp (Ltot.comp Sg.symm.toContinuousLinearMap)
  let K : Yg →L[ℝ] Wg := Sg.toContinuousLinearMap.comp (Jg.comp carry.toContinuousLinearMap)
  have hBoth := inverse_across_continuous_equivalences Sg carry Ltot Jg hLJg hJgL
  refine ⟨c, gradG, Q, K, hCExact, ?_, hBoth.1, hBoth.2, ?_, ?_⟩
  · intro u j
    change (grad (Sg.symm u) j).val = (u.val.val.2.1 j, u.val.val.2.2 j)
    rw [hGrad, hSgBackJets u]
  · intro y
    change ‖Sg (Jg (carry y))‖ ≤ Cinv * ‖y‖
    calc
      _ ≤ ‖Sg.toContinuousLinearMap‖ * ‖Jg (carry y)‖ := Sg.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖Sg.toContinuousLinearMap‖ * (Γ * ‖carry y‖) :=
        mul_le_mul_of_nonneg_left (hJgBound (carry y)) (norm_nonneg _)
      _ ≤ ‖Sg.toContinuousLinearMap‖ * (Γ * (‖carry.toContinuousLinearMap‖ * ‖y‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (carry.toContinuousLinearMap.le_opNorm _) hΓ) (norm_nonneg _)
      _ = Cinv * ‖y‖ := by rw [← mul_assoc, ← mul_assoc]
  · intro u
    let uflat := Sg.symm u
    let yflat := Ltot uflat
    have hQValue : (Q u).val = M.symm yflat.val := hCarryBack yflat
    have hOutBulk : (fun x : E4 => (Q u).val.1 x) =ᵐ[μg]
        fun x => (ρ x)⁻¹ • yflat.val.1 x := by
      rw [hQValue]
      exact (hPhysicalData yflat.val).1
    have hOutBoundary : (fun θ : S => (Q u).val.2.val.1 θ) =ᵐ[σg]
        fun θ => (β θ)⁻¹ • yflat.val.2.val.1 θ := by
      rw [hQValue]
      exact (hPhysicalData yflat.val).2.1
    have hUFlat : uflat.val.val.2 = u.val.val.2 := hSgBackJets u
    constructor
    · apply hOutBulk.trans
      have hRow := hμTo.ae_eq (hSignedRows uflat).1
      have hBallWeighted : ∀ᵐ x ∂μg, x ∈ B := hBallAE.filter_mono hμTo.ae_le
      filter_upwards [hRow, hBallWeighted] with x hxRow hx
      change yflat.val.1 x = _ at hxRow
      have hDivergence := metric_divergence_agrees hGflat hx
        (fun j => u.val.val.2.1 j x) (fun j i => u.val.val.2.2 j i x)
      rw [hxRow, hUFlat, hDivergence]
    · apply hOutBoundary.trans
      have hRow := hσTo.ae_eq (hSignedRows uflat).2
      filter_upwards [hRow] with θ hθ
      have hθC : (θ : E4) ∈ C := Metric.sphere_subset_closedBall θ.property
      change yflat.val.2.val.1 θ = _ at hθ
      rw [hθ, hGflat hθC]
      exact recover_normal_row (β θ) (hNExact θ).1 (fun i => (θ : E4) i) (n θ)
        (G (θ : E4)) (fun j => (tr (gradG u j)).val.1 θ) (hNExact θ).2.2.2

#print axioms the_same_unit_ball_p3_has_its_actual_physical_weighted_neumann_inverse

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3HasItsActualPhysicalWeightedNeumannInverse
