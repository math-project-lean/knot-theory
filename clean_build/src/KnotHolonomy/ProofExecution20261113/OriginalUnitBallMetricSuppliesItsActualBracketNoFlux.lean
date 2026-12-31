import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3WeakFirstJetsHaveTheirActualGreenAndBracketFlux
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3MetricActsOnItsActualWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricSuppliesItsActualDensityAndConormalBounds

noncomputable section
open MeasureTheory Set Filter Function Matrix
open scoped _root_.Topology ContDiff ENNReal NNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricSuppliesItsActualBracketNoFlux

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev E4 := S4StereographicMetric.E4
private abbrev V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
private abbrev B := Metric.ball (0 : E4) 1
private abbrev C := Metric.closedBall (0 : E4) 1
private abbrev S := ↥(Metric.sphere (0 : E4) 1)
private abbrev μ : Measure E4 := (volume : Measure E4).restrict B
private abbrev σ : Measure S := (volume : Measure E4).toSphere
private abbrev U := Lp V 3 μ
private abbrev U₄ := Lp V 4 μ
private abbrev FirstJets := U × (Fin 4 → U)
private abbrev TraceAmbient := Lp V 3 σ × Lp V 3 (σ.prod σ)
private abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

private theorem ae_closed_ball : ∀ᵐ x ∂μ, x ∈ C :=
  (ae_restrict_mem (μ := (volume : Measure E4)) Metric.isOpen_ball.measurableSet).mono
    (fun _ h => Metric.ball_subset_closedBall h)

private theorem bounded_read_l4 (w : E4 → ℝ) (hw : Measurable w) (a : U₄) {m : ℝ}
    (hBound : ∀ᵐ x ∂μ, |w x| ≤ m) :
    ∃ p : U₄, (fun x : E4 => p x) =ᵐ[μ] (fun x => w x • a x) ∧ ‖p‖ ≤ m * ‖a‖ := by
  let read : E4 → V := fun x => w x • a x
  have hMeas : AEStronglyMeasurable read μ := hw.aestronglyMeasurable.smul (Lp.aestronglyMeasurable a)
  have hPoint : ∀ᵐ x ∂μ, ‖read x‖ ≤ m * ‖a x‖ := by
    filter_upwards [hBound] with x hx
    exact (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  let hMem : MemLp read 4 μ := (Lp.memLp a).of_le_mul hMeas hPoint
  let p := hMem.toLp read
  refine ⟨p, hMem.coeFn_toLp, Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  filter_upwards [hMem.coeFn_toLp, hPoint] with x hx hb
  exact (congrArg (fun z : V => ‖z‖) (show p x = read x from hx)).trans_le hb

private theorem metric_rows_l4 (G : E4 → M4) (m₀ : ℝ) (a : Fin 4 → U₄)
    (hMeas : ∀ i j, Measurable (fun x => G x i j))
    (hBound : ∀ i j, ∀ᵐ x ∂μ, |G x i j| ≤ m₀) :
    ∃ c : Fin 4 → U₄,
      (∀ i, (fun x : E4 => c i x) =ᵐ[μ] fun x => ∑ j : Fin 4, G x i j • a j x) ∧
      (∀ i, ‖c i‖ ≤ m₀ * (∑ j : Fin 4, ‖a j‖)) ∧
      (∑ i : Fin 4, ‖c i‖) ≤ 4 * m₀ * (∑ j : Fin 4, ‖a j‖) := by
  choose piece hRead hNorm using fun i j => bounded_read_l4 (fun x => G x i j) (hMeas i j) (a j) (hBound i j)
  let c : Fin 4 → U₄ := fun i => ∑ j : Fin 4, piece i j
  have hEach (i : Fin 4) : ‖c i‖ ≤ m₀ * (∑ j : Fin 4, ‖a j‖) := calc
    ‖c i‖ ≤ ∑ j : Fin 4, ‖piece i j‖ := norm_sum_le Finset.univ (piece i)
    _ ≤ ∑ j : Fin 4, m₀ * ‖a j‖ := Finset.sum_le_sum (fun j _ => hNorm i j)
    _ = _ := (Finset.mul_sum _ _ _).symm
  refine ⟨c, ?_, hEach, ?_⟩
  · intro i
    refine (Lp.coeFn_fun_finsetSum Finset.univ (piece i)).trans ?_
    filter_upwards [ae_all_iff.mpr (hRead i)] with x hx
    exact Finset.sum_congr rfl fun j _ => hx j
  · calc
      (∑ i : Fin 4, ‖c i‖) ≤ ∑ _i : Fin 4, m₀ * (∑ j : Fin 4, ‖a j‖) :=
        Finset.sum_le_sum fun i _ => hEach i
      _ = _ := by simp [mul_assoc]

private abbrev derivativeRow {X : Submodule ℝ FirstJets}
    (G : E4 → M4) (a : Fin 4 → X) (i : Fin 4) (x : E4) : V :=
  ∑ j : Fin 4, ((fderiv ℝ (fun y : E4 => G y i j) x (S4StereographicMetric.basis i)) •
    (a j).val.1 x + G x i j • (a j).val.2 i x)

private theorem weighted_diagonal_zero {X : Submodule ℝ FirstJets} (G : E4 → M4) (ρ : E4 → ℝ)
    (a c : Fin 4 → X) (hρ : ∀ᵐ x ∂μ, 0 < ρ x)
    (hRows : ∀ i, (fun x : E4 => (c i).val.2 i x) =ᵐ[μ] derivativeRow G a i)
    (hZero : (fun x : E4 => -(ρ x)⁻¹ • (∑ i : Fin 4, derivativeRow G a i x)) =ᵐ[μ] 0) :
    (∑ i : Fin 4, (c i).val.2 i) = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  refine (Lp.coeFn_fun_finsetSum Finset.univ (fun i => (c i).val.2 i)).trans ?_
  filter_upwards [hρ, ae_all_iff.mpr hRows, hZero] with x hPos hRow hNull
  change (-(ρ x)⁻¹) • (∑ i : Fin 4, derivativeRow G a i x) = (0 : V) at hNull
  have hScale : -(ρ x)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hPos.ne')
  exact (Finset.sum_congr rfl fun i _ => hRow i).trans ((smul_eq_zero.mp hNull).resolve_left hScale)

private theorem weighted_trace_zero {Trace : Submodule ℝ TraceAmbient} {X : Submodule ℝ FirstJets}
    (tr : X →L[ℝ] Trace) (G : E4 → M4) (β : S → ℝ) (normal : S → Fin 4 → ℝ) (a c : Fin 4 → X)
    (hConormal : ∀ (θ : S) (j : Fin 4), ∑ i : Fin 4, (θ : E4) i * G (θ : E4) i j = β θ * normal θ j)
    (hTrace : ∀ i, (fun θ : S => (tr (c i)).val.1 θ) =ᵐ[σ]
      fun θ => ∑ j : Fin 4, G (θ : E4) i j • (tr (a j)).val.1 θ)
    (hZero : (fun θ : S => ∑ j : Fin 4, normal θ j • (tr (a j)).val.1 θ) =ᵐ[σ] 0) :
    (fun θ : S => ∑ i : Fin 4, (θ : E4) i • (tr (c i)).val.1 θ) =ᵐ[σ] 0 := by
  filter_upwards [ae_all_iff.mpr hTrace, hZero] with θ hRows hNormal
  let x : E4 := θ
  let f : Fin 4 → V := fun j => (tr (a j)).val.1 θ
  change (∑ j : Fin 4, normal θ j • f j) = (0 : V) at hNormal
  calc
    (∑ i : Fin 4, x i • (tr (c i)).val.1 θ) = ∑ i : Fin 4, x i • (∑ j : Fin 4, G x i j • f j) :=
      Finset.sum_congr rfl fun i _ => congrArg (fun v : V => x i • v) (hRows i)
    _ = ∑ i : Fin 4, ∑ j : Fin 4, (x i * G x i j) • f j := by
      simp only [Finset.smul_sum, smul_smul]
    _ = ∑ j : Fin 4, ∑ i : Fin 4, (x i * G x i j) • f j := Finset.sum_comm
    _ = ∑ j : Fin 4, (∑ i : Fin 4, x i * G x i j) • f j := by
      simp only [Finset.sum_smul]
    _ = ∑ j : Fin 4, (β θ * normal θ j) • f j :=
      Finset.sum_congr rfl fun j _ => congrArg (fun a : ℝ => a • f j) (hConormal θ j)
    _ = β θ • (∑ j : Fin 4, normal θ j • f j) := by
      simp only [Finset.smul_sum, smul_smul]
    _ = 0 := by rw [hNormal, smul_zero]

theorem the_same_unit_ball_metric_supplies_its_actual_bracket_no_flux :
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
        let ballClosed := Metric.closedBall (0 : E4) 1
        letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
        ∀ (g : E4 → Matrix (Fin 4) (Fin 4) ℝ),
          (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
          (∀ x ∈ ballClosed, (g x).PosDef) →
          ∃ (ρ : E4 → ℝ) (β : S → ℝ) (G : E4 → Matrix (Fin 4) (Fin 4) ℝ)
            (normal : S → Fin 4 → ℝ) (m₀ m₁ : ℝ)
            (multiply : (Fin 4 → X) →L[ℝ] (Fin 4 → X)),
            (∀ x ∈ ballClosed, 0 < ρ x ∧ ρ x = Real.sqrt (g x).det ∧ G x = ρ x • (g x)⁻¹) ∧
            (∀ θ : S,
              let x : E4 := θ
              let u := fun i : Fin 4 => x i
              let d := Real.sqrt (dotProduct u (((g x)⁻¹).mulVec u))
              0 < β θ ∧ β θ = ρ x * d ∧ normal θ = d⁻¹ • ((g x)⁻¹).mulVec u ∧
              ∀ j : Fin 4, ∑ i : Fin 4, u i * G x i j = β θ * normal θ j) ∧
            (0 ≤ m₀ ∧ 0 ≤ m₁) ∧ ‖multiply‖ ≤ 4 * (m₀ + m₁) ∧
            (∀ x ∈ ballClosed, ∀ i j : Fin 4, |G x i j| ≤ m₀) ∧
            (∀ a : Fin 4 → X, ∀ i : Fin 4,
              ((fun x : E4 => (multiply a i).val.1 x) =ᵐ[μ]
                fun x => ∑ j : Fin 4, G x i j • (a j).val.1 x) ∧
              (∀ k : Fin 4, (fun x : E4 => (multiply a i).val.2 k x) =ᵐ[μ]
                fun x => ∑ j : Fin 4, ((fderiv ℝ (fun y : E4 => G y i j) x (b k)) • (a j).val.1 x +
                  G x i j • (a j).val.2 k x)) ∧
              ((fun θ : S => (tr (multiply a i)).val.1 θ) =ᵐ[σ]
                fun θ => ∑ j : Fin 4, G (θ : E4) i j • (tr (a j)).val.1 θ)) ∧
            ∀ (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ),
              (∀ j, (fun x : E4 => a₄ j x) =ᵐ[μ] fun x => (a j).val.1 x) →
              let δg := fun x : E4 => -(ρ x)⁻¹ •
                (∑ i : Fin 4, ∑ j : Fin 4,
                  ((fderiv ℝ (fun y : E4 => G y i j) x (b i)) • (a j).val.1 x +
                    G x i j • (a j).val.2 i x))
              let agNormal := fun θ : S => ∑ j : Fin 4, normal θ j • (tr (a j)).val.1 θ
              δg =ᵐ[μ] 0 → agNormal =ᵐ[σ] 0 →
              ∃ c₄ : Fin 4 → Lp V 4 μ,
                (∀ i, (fun x : E4 => c₄ i x) =ᵐ[μ] fun x => (multiply a i).val.1 x) ∧
                (∀ i, ‖c₄ i‖ ≤ m₀ * (∑ j : Fin 4, ‖a₄ j‖)) ∧
                (∑ i : Fin 4, ‖c₄ i‖) ≤ 4 * m₀ * (∑ j : Fin 4, ‖a₄ j‖) ∧
                (∑ i : Fin 4, (multiply a i).val.2 i) = 0 ∧
                (fun θ : S => ∑ i : Fin 4, (θ : E4) i • (tr (multiply a i)).val.1 θ) =ᵐ[σ] 0 ∧
                let bracket :=
                  KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear
                ∀ (u : E4 → V), ContDiff ℝ ∞ u → HasCompactSupport u →
                  (∫ x : E4, (∑ i : Fin 4, bracket (c₄ i x) (fderiv ℝ u x (b i))) ∂μ) = 0 := by
  have hFirst :=
    KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3WeakFirstJetsHaveTheirActualGreenAndBracketFlux.the_same_unit_ball_p3_weak_first_jets_have_their_actual_green_and_bracket_flux
  have hMultiplication :=
    KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3MetricActsOnItsActualWeakJets.the_same_unit_ball_p3_metric_acts_on_its_actual_weak_jets
  have hMetric :=
    KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricSuppliesItsActualDensityAndConormalBounds.the_same_unit_ball_metric_supplies_its_actual_density_and_conormal_bounds
  intro E₄ coeff sphere surface ball bulk basis U₃ traceBulk tracePair angle gap weak agrees Trace hTrace hComplete
  obtain ⟨X, hX, tr, Ctr, hCtr, hTrNorm, hCore, hTraceCore, hApprox, _, hNoFlux⟩ :=
    hFirst Trace hTrace hComplete
  refine ⟨X, hX, tr, Ctr, hCtr, hTrNorm, hCore, hTraceCore, hApprox, ?_⟩
  intro ballClosed g hg hSPD
  obtain ⟨ρ, β, G, normal, mρ, Mρ, mβ, Mβ, Lβ, K, m₀, m₁, hρ, hβ, hG,
    hSigns, hBulk, hConormal, hLip, hKernel, hCoeff, hDerivative⟩ := hMetric g hg hSPD
  obtain ⟨hmρ, hMρ, hmβ, hMβ, hLβ, hK, hm₀, hm₁⟩ := hSigns
  have hρPos (x : E4) (hx : x ∈ C) : 0 < ρ x := hmρ.trans_le (hBulk x hx).2.2.1
  have hRows (θ : S) (j : Fin 4) :
      (∑ i : Fin 4, (θ : E4) i * G (θ : E4) i j) = β θ * normal θ j := by
    obtain ⟨_, _, _, _, _, _, _, hRow⟩ := hConormal θ
    exact hRow j
  have hCoeffAE (i j : Fin 4) : ∀ᵐ x ∂μ, |G x i j| ≤ m₀ :=
    ae_closed_ball.mono (fun x hx => hCoeff x hx i j)
  have hDerivativeAE (i j k : Fin 4) :
      ∀ᵐ x ∂μ, |fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)| ≤ m₁ :=
    ae_closed_ball.mono (fun x hx => hDerivative x hx i j k)
  obtain ⟨multiply, hMulNorm, hMultiply⟩ :=
    hMultiplication Trace hTrace X tr hX
      (fun F a hF hCompact hAgree => (hTraceCore F a hF hCompact hAgree).1)
      (fun a => by
        obtain ⟨F, approx, hFA, hLimit, _⟩ := hApprox a
        exact ⟨F, approx, hFA, hLimit⟩)
      G m₀ m₁ hm₀ hm₁ hG hCoeffAE hDerivativeAE
  refine ⟨ρ, β, G, normal, m₀, m₁, multiply, ?_, ?_, ⟨hm₀, hm₁⟩,
    hMulNorm, hCoeff, hMultiply, ?_⟩
  · intro x hx
    exact ⟨hρPos x hx, (hBulk x hx).1, (hBulk x hx).2.1⟩
  · intro θ
    obtain ⟨hβFormula, hnFormula, hLower, _, _, _, _, hRow⟩ := hConormal θ
    exact ⟨hmβ.trans_le hLower, hβFormula, hnFormula, hRow⟩
  · intro a a₄ hA δg agNormal hD hN
    have hDiagonal := weighted_diagonal_zero G ρ a (multiply a) (ae_closed_ball.mono hρPos)
      (fun i => (hMultiply a i).2.1 i) hD
    have hNormal := weighted_trace_zero tr G β normal a (multiply a) hRows
      (fun i => (hMultiply a i).2.2) hN
    obtain ⟨c₄, hValues, hEach, hSum⟩ := metric_rows_l4 G m₀ a₄
      (fun i j => (hG i j).continuous.measurable) hCoeffAE
    have hRead (i : Fin 4) : (fun x : E4 => c₄ i x) =ᵐ[μ] (fun x => (multiply a i).val.1 x) := by
      filter_upwards [hValues i, (hMultiply a i).1, ae_all_iff.mpr hA] with x hc hm ha
      exact hc.trans ((Finset.sum_congr rfl fun j _ => congrArg (fun v : V => G x i j • v) (ha j)).trans hm.symm)
    exact ⟨c₄, hRead, hEach, hSum, hDiagonal, hNormal,
      (hNoFlux (multiply a) c₄ hRead hDiagonal hNormal).2⟩

#print axioms the_same_unit_ball_metric_supplies_its_actual_bracket_no_flux

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricSuppliesItsActualBracketNoFlux
