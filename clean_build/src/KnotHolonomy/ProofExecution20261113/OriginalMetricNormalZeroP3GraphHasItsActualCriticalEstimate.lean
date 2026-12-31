import KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualCriticalValues
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallNormalZeroP3GraphHasItsActualEstimate

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroP3GraphHasItsActualCriticalEstimate

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)

abbrev L := Lp V 3 μ
abbrev BoundaryLp := Lp V 3 σ
abbrev Jet := L × (Fin 4 → L)
abbrev FieldJet := Fin 4 → Jet

def weakJet (a : Jet) : Prop :=
  ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ball →
    ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) =
      -(∫ x : E4, fderiv ℝ ψ x (S4StereographicMetric.basis i) • a.1 x ∂μ)

def agrees (a : Jet) (F : E4 → V) : Prop :=
  (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
  ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ]
    fun x => fderiv ℝ F x (S4StereographicMetric.basis i)

def graphRead {X : Submodule ℝ Jet} (a : Fin 4 → X) : FieldJet :=
  fun i => (a i).val

def graphDiv (a : FieldJet) : L :=
  ∑ i : Fin 4, (a i).2 i

def graphCurl (a : FieldJet) (i j : Fin 4) : L :=
  (a j).2 i - (a i).2 j

def metricDelta (ρ : E4 → ℝ) (G : MetricField) (a : FieldJet) (x : E4) : V :=
  -(ρ x)⁻¹ • (∑ i : Fin 4, ∑ j : Fin 4,
    (fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis i) • (a j).1 x +
      G x i j • (a j).2 i x))


def graphValues (a : FieldJet) : Fin 4 → L := fun i => (a i).1

def ExpectedActualCurvedP3Absorption : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (a c : FieldJet) (C A η : ℝ), 0 < C → 0 < A → 0 ≤ η →
    (1 + 3 * C) * A * η ≤ 1 / 2 →
    ‖c‖ ≤ C * (‖graphDiv c‖ + ‖graphCurl c‖ + ‖graphValues c‖) →
    ‖c - a‖ ≤ A * η * ‖a‖ →
    (∀ i j, ‖graphCurl c i j - graphCurl a i j‖ ≤ 2 * A * η * ‖a‖) →
    ‖a‖ ≤ (2 * C) * (‖graphDiv c‖ + ‖graphCurl a‖ + ‖graphValues a‖)

def ExpectedSameActualMetricNormalZeroP3WithCriticalValues : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∃ (X : Submodule ℝ Jet) (tr : X →L[ℝ] BoundaryLp),
    (X : Set Jet) = {a | weakJet a} ∧ IsClosed (X : Set Jet) ∧ CompleteSpace X ∧
    (∀ a b : X, a.val.1 = b.val.1 → a = b) ∧
    (∀ (a : X) (F : E4 → V), ContDiff ℝ ∞ F → HasCompactSupport F → agrees a.val F →
      (fun θ : Sphere => tr a θ) =ᵐ[σ] fun θ => F (θ : E4)) ∧
    (∀ a : X, ∃ (F : ℕ → E4 → V) (v : ℕ → X),
      (∀ m, ContDiff ℝ ∞ (F m) ∧ HasCompactSupport (F m) ∧ agrees (v m).val (F m)) ∧
        Tendsto v atTop (nhds a)) ∧
    ∃ A C C₁₂ : ℝ, 0 < A ∧ 0 < C ∧ 0 < C₁₂ ∧ ∀ g : MetricField,
      (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) → (∀ x ∈ ClosedBall, (g x).PosDef) →
      ∃ (ρ : E4 → ℝ) (β : Sphere → ℝ) (G : MetricField) (n : Sphere → Fin 4 → ℝ)
        (P : (Fin 4 → X) →L[ℝ] (Fin 4 → X)),
        ContDiff ℝ ∞ ρ ∧ Measurable β ∧ (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) ∧
        (∀ x ∈ ClosedBall, 0 < ρ x ∧ ρ x = Real.sqrt (g x).det ∧ G x = ρ x • (g x)⁻¹) ∧
        (∀ θ : Sphere,
          let x : E4 := θ
          let u := fun i : Fin 4 => x i
          let t := Real.sqrt (dotProduct u (((g x)⁻¹).mulVec u))
          0 < β θ ∧ β θ = ρ x * t ∧ n θ = t⁻¹ • ((g x)⁻¹).mulVec u ∧
          ∀ j : Fin 4, ∑ i : Fin 4, u i * G x i j = β θ * n θ j) ∧
        (∀ a : Fin 4 → X, ∀ i : Fin 4,
          ((fun x : E4 => (P a i).val.1 x) =ᵐ[μ] fun x =>
            ∑ j : Fin 4, G x i j • (a j).val.1 x) ∧
          (∀ k : Fin 4, (fun x : E4 => (P a i).val.2 k x) =ᵐ[μ] fun x =>
            ∑ j : Fin 4, (fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k) • (a j).val.1 x +
              G x i j • (a j).val.2 k x)) ∧
          ((fun θ : Sphere => tr (P a i) θ) =ᵐ[σ] fun θ =>
            ∑ j : Fin 4, G (θ : E4) i j • tr (a j) θ)) ∧
        (∀ a : Fin 4 → X,
          let an := fun θ : Sphere => ∑ j : Fin 4, n θ j • tr (a j) θ
          let en := fun θ : Sphere => ∑ i : Fin 4, (θ : E4) i • tr (P a i) θ
          (en =ᵐ[σ] 0 ↔ an =ᵐ[σ] 0)) ∧
        ∀ (η₀ η₁ : ℝ), 0 ≤ η₀ → 0 ≤ η₁ → (1 + 3 * C) * A * (η₀ + η₁) ≤ 1 / 2 →
          (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ η₀) →
          (∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
            |fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)| ≤ η₁) →
          ∀ a : Fin 4 → X,
            (fun θ : Sphere => ∑ j : Fin 4, n θ j • tr (a j) θ) =ᵐ[σ] (0 : Sphere → V) →
            let u := graphRead a
            let c := graphRead (P a)
            ∃ δ : L,
              ((fun x : E4 => δ x) =ᵐ[μ] metricDelta ρ G u) ∧
              ((fun x : E4 => -(graphDiv c) x) =ᵐ[μ] fun x => ρ x • δ x) ∧
              ‖u‖ ≤ (2 * C) * (‖graphDiv c‖ + ‖graphCurl u‖ + ‖graphValues u‖) ∧
              (∀ M : ℝ, 0 ≤ M → (∀ x ∈ ClosedBall, |ρ x| ≤ M) →
                ‖u‖ ≤ (2 * C) * (M * ‖δ‖ + ‖graphCurl u‖ + ‖graphValues u‖)) ∧
              ∃ v : Fin 4 → Lp V 12 μ,
                (∀ i : Fin 4, (fun x : E4 => v i x) =ᵐ[μ] fun x => (u i).1 x) ∧
                ‖v‖ ≤ C₁₂ * ‖u‖ ∧
                ∀ M : ℝ, 0 ≤ M → (∀ x ∈ ClosedBall, |ρ x| ≤ M) →
                  ‖u‖ + ‖v‖ ≤ (2 * C * (1 + C₁₂)) *
                    (M * ‖δ‖ + ‖graphCurl u‖ + ‖graphValues u‖)


local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem norm_le_difference_add {W : Type*} [SeminormedAddCommGroup W] (x y : W) :
    ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
  calc
    ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le (x - y) y

set_option backward.isDefEq.respectTransparency false in
private theorem graph_values_difference_le (a c : FieldJet) :
    ‖graphValues c - graphValues a‖ ≤ ‖c - a‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (c - a))).2
  intro i
  exact (le_max_left ‖((c - a) i).1‖ ‖((c - a) i).2‖).trans (norm_le_pi_norm (c - a) i)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_p3_graph_absorbs_its_actual_metric_defect :
    ExpectedActualCurvedP3Absorption := by
  dsimp only [ExpectedActualCurvedP3Absorption]
  intro a c C A η hC hA hη hSmall hEuclidean hClose hCurl
  have hValues : ‖graphValues c‖ ≤ ‖graphValues a‖ + A * η * ‖a‖ := by
    calc
      _ ≤ ‖graphValues c - graphValues a‖ + ‖graphValues a‖ :=
        norm_le_difference_add (graphValues c) (graphValues a)
      _ ≤ A * η * ‖a‖ + ‖graphValues a‖ :=
        add_le_add ((graph_values_difference_le a c).trans hClose) le_rfl
      _ = _ := add_comm _ _
  have hCurlBound : ‖graphCurl c‖ ≤ ‖graphCurl a‖ + 2 * A * η * ‖a‖ := by
    have hNonneg : 0 ≤ ‖graphCurl a‖ + 2 * A * η * ‖a‖ := by positivity
    apply (pi_norm_le_iff_of_nonneg hNonneg).2
    intro i
    apply (pi_norm_le_iff_of_nonneg hNonneg).2
    intro j
    calc
      _ ≤ ‖graphCurl c i j - graphCurl a i j‖ + ‖graphCurl a i j‖ :=
        norm_le_difference_add (graphCurl c i j) (graphCurl a i j)
      _ ≤ 2 * A * η * ‖a‖ + ‖graphCurl a‖ :=
        add_le_add (hCurl i j)
          ((norm_le_pi_norm (graphCurl a i) j).trans (norm_le_pi_norm (graphCurl a) i))
      _ = _ := add_comm _ _
  have hNear : ‖a‖ ≤ ‖c - a‖ + ‖c‖ :=
    (norm_le_difference_add a c).trans_eq
      (congrArg (fun r : ℝ => r + ‖c‖) (norm_sub_rev a c))
  have hAbsorb : ‖a‖ ≤ C * (‖graphDiv c‖ + ‖graphCurl a‖ + ‖graphValues a‖) +
      ((1 + 3 * C) * A * η) * ‖a‖ := by
    calc
      _ ≤ A * η * ‖a‖ + C * (‖graphDiv c‖ + ‖graphCurl c‖ + ‖graphValues c‖) :=
        hNear.trans (add_le_add hClose hEuclidean)
      _ ≤ A * η * ‖a‖ + C * (‖graphDiv c‖ +
          (‖graphCurl a‖ + 2 * A * η * ‖a‖) + (‖graphValues a‖ + A * η * ‖a‖)) := by
        gcongr
      _ = _ := by ring
  have hSmallNorm := mul_le_mul_of_nonneg_right hSmall (norm_nonneg a)
  linarith only [hAbsorb, hSmallNorm]

open private bounded_coefficient_mem_norm from KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricCarriesItsActualFirstOrderNormalGraph

set_option maxHeartbeats 1400000 in
private theorem density_divergence_representative
    (ρ : E4 → ℝ) (hρ : Continuous ρ) (hPos : ∀ x ∈ ClosedBall, 0 < ρ x)
    (D : L) (δg : E4 → V)
    (hSigned : (fun x : E4 => -D x) =ᵐ[μ] fun x => ρ x • δg x) :
    ∃ δ : L, (fun x : E4 => δ x) =ᵐ[μ] δg ∧
      ((fun x : E4 => -D x) =ᵐ[μ] fun x => ρ x • δ x) ∧
      ∀ M : ℝ, (∀ x ∈ ClosedBall, |ρ x| ≤ M) → ‖D‖ ≤ M * ‖δ‖ := by

  have hMem : ∀ᵐ x ∂μ, x ∈ ClosedBall :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun _ hx => Metric.ball_subset_closedBall hx
  obtain ⟨x₀, hx₀, hMin⟩ := (isCompact_closedBall (0 : E4) 1).exists_isMinOn
    ⟨0, by simp⟩ hρ.continuousOn
  have hm : 0 < ρ x₀ := hPos x₀ hx₀
  have hInvBound : ∀ᵐ x ∂μ, |-(ρ x)⁻¹| ≤ (ρ x₀)⁻¹ := by
    filter_upwards [hMem] with x hx
    rw [abs_neg, abs_of_pos (inv_pos.mpr (hPos x hx))]
    exact inv_anti₀ hm (hMin hx)
  obtain ⟨hδ, _⟩ := bounded_coefficient_mem_norm (p := 3) (μ := μ)
    (fun x => -(ρ x)⁻¹) (inv_nonneg.mpr hm.le) hρ.measurable.inv.neg hInvBound D
  let δ : L := hδ.toLp _
  have hRead : (fun x : E4 => δ x) =ᵐ[μ] δg := by
    filter_upwards [hδ.coeFn_toLp, hSigned, hMem] with x hδx hx hBall
    rw [show δ x = -(ρ x)⁻¹ • D x from hδx, neg_smul, ← smul_neg, hx,
      smul_smul, inv_mul_cancel₀ (hPos x hBall).ne', one_smul]
  have hDensity : (fun x : E4 => -D x) =ᵐ[μ] fun x => ρ x • δ x :=
    hSigned.trans (hRead.symm.mono fun x hx => congrArg (fun v : V => ρ x • v) hx)
  refine ⟨δ, hRead, hDensity, fun M hM => ?_⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hDensity, hMem] with x hx hBall
  calc
    ‖D x‖ = ‖-(D x)‖ := (norm_neg _).symm
    _ = |ρ x| * ‖δ x‖ := by rw [hx, norm_smul, Real.norm_eq_abs]
    _ ≤ M * ‖δ x‖ := mul_le_mul_of_nonneg_right (hM x hBall) (norm_nonneg _)

open OriginalUnitBallNormalZeroP3GraphHasItsActualEstimate (ExpectedActualSameNormalZeroBallP3GraphEstimate)

set_option backward.isDefEq.respectTransparency false in
private theorem field_max_le_values_and_derivatives (u : FieldJet) :
    ‖u‖ ≤ ‖graphValues u‖ + ‖fun k i : Fin 4 => (u i).2 k‖ := by
  let D : Fin 4 → Fin 4 → L := fun k i => (u i).2 k
  have hD : 0 ≤ ‖D‖ := norm_nonneg D
  have hV : 0 ≤ ‖graphValues u‖ := norm_nonneg (graphValues u)
  apply (pi_norm_le_iff_of_nonneg (add_nonneg hV hD)).2
  intro i
  change max ‖(u i).1‖ ‖(u i).2‖ ≤ ‖graphValues u‖ + ‖D‖
  refine max_le ((norm_le_pi_norm (graphValues u) i).trans (le_add_of_nonneg_right hD)) ?_
  apply (pi_norm_le_iff_of_nonneg (add_nonneg hV hD)).2
  intro k
  exact ((norm_le_pi_norm (D k) i).trans (norm_le_pi_norm D k)).trans
    (le_add_of_nonneg_left hV)

set_option backward.isDefEq.respectTransparency false in
private theorem component_value_and_slopes_le (u : FieldJet) (i : Fin 4) :
    ‖(u i).1‖ + (∑ k : Fin 4, ‖(u i).2 k‖) ≤ 5 * ‖u‖ := by
  have hi := norm_le_pi_norm u i
  have hValue : ‖(u i).1‖ ≤ ‖u‖ :=
    (le_max_left ‖(u i).1‖ ‖(u i).2‖).trans hi
  have hSlope (k : Fin 4) : ‖(u i).2 k‖ ≤ ‖u‖ :=
    (norm_le_pi_norm (u i).2 k).trans ((le_max_right ‖(u i).1‖ ‖(u i).2‖).trans hi)
  calc
    _ ≤ ‖u‖ + ∑ _ : Fin 4, ‖u‖ :=
      add_le_add hValue (Finset.sum_le_sum fun k _ => hSlope k)
    _ = _ := by
      norm_num [Finset.sum_const, nsmul_eq_mul]
      ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
private theorem curved_p3_impl (hGraph : ExpectedActualSameNormalZeroBallP3GraphEstimate) :
    ExpectedSameActualMetricNormalZeroP3WithCriticalValues := by
  dsimp only [ExpectedSameActualMetricNormalZeroP3WithCriticalValues]
  let _ : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨X, tr, hX, hClosed, hComplete, hUnique, hTrace, hDense, _, _, _, _, C, hC, hNormalEstimate⟩ :=
    hGraph
  change Submodule ℝ Jet at X
  refine ⟨X, tr, hX, hClosed, hComplete, hUnique, hTrace, hDense, ?_⟩
  obtain ⟨A, hA, hMetric⟩ :=
    OriginalUnitBallMetricCarriesItsActualFirstOrderNormalGraph.the_same_metric_carries_its_actual_first_order_normal_graph
      (3 : ℝ≥0∞) (Or.inr rfl) X tr hX hTrace hDense
  obtain ⟨Cₛ, hCₛ, hCritical⟩ :=
    OriginalMetricNormalZeroGraphHasItsActualCriticalValues.the_same_unit_ball_weak_first_jet_has_its_actual_critical_value
      3 12 (Or.inr ⟨rfl, rfl⟩)
  let C₁₂ : ℝ := 5 * Cₛ
  have hC₁₂ : 0 < C₁₂ := mul_pos (by norm_num) hCₛ
  refine ⟨A, C, C₁₂, hA, hC, hC₁₂, ?_⟩
  intro g hg hPos
  obtain ⟨ρ, β, G, n, P, hρ, hβ, hG, hBulk, hNormal, hRows, hSigned, hError⟩ := hMetric g hg hPos
  refine ⟨ρ, β, G, n, P, hρ, hβ, hG, hBulk, hNormal, hRows, fun a => (hSigned a).2.2.2, ?_⟩
  intro η₀ η₁ hη₀ hη₁ hSmall hG₀ hG₁ a ha
  let u := graphRead a
  let c := graphRead (P a)
  have hEuclidean : ‖c‖ ≤ C * (‖graphDiv c‖ + ‖graphCurl c‖ + ‖graphValues c‖) :=
    (field_max_le_values_and_derivatives c).trans
      (hNormalEstimate (P a) ((hSigned a).2.2.2.mpr ha))
  have hErrorA := hError η₀ η₁ hη₀ hη₁ hG₀ hG₁ a
  have hClose : ‖c - u‖ ≤ A * (η₀ + η₁) * ‖u‖ := hErrorA.1
  have hCurl (i j : Fin 4) :
      ‖graphCurl c i j - graphCurl u i j‖ ≤ 2 * A * (η₀ + η₁) * ‖u‖ :=
    hErrorA.2 i j
  have hNorm : ‖u‖ ≤ (2 * C) * (‖graphDiv c‖ + ‖graphCurl u‖ + ‖graphValues u‖) :=
    the_same_p3_graph_absorbs_its_actual_metric_defect u c C A (η₀ + η₁)
      hC hA (add_nonneg hη₀ hη₁) hSmall hEuclidean hClose hCurl
  have hDivRead : (fun x : E4 => graphDiv c x) =ᵐ[μ] fun x => ∑ i : Fin 4, (P a i).val.2 i x :=
    Lp.coeFn_fun_finsetSum Finset.univ (fun i => (P a i).val.2 i)
  have hSign : (fun x : E4 => -(graphDiv c) x) =ᵐ[μ] fun x => ρ x • metricDelta ρ G u x :=
    (hDivRead.fun_comp Neg.neg).trans (hSigned a).1
  obtain ⟨δ, hRead, hScale, hDnorm⟩ := density_divergence_representative ρ hρ.continuous
    (fun x hx => (hBulk x hx).1) (graphDiv c) (metricDelta ρ G u) hSign
  have hDensityNorm (M : ℝ) (hM : ∀ x ∈ ClosedBall, |ρ x| ≤ M) :
      ‖u‖ ≤ (2 * C) * (M * ‖δ‖ + ‖graphCurl u‖ + ‖graphValues u‖) :=
    hNorm.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hDnorm M hM) le_rfl) le_rfl)
      (mul_nonneg (by norm_num) hC.le))
  refine ⟨δ, hRead, hScale, hNorm, fun M _ hM => hDensityNorm M hM, ?_⟩
  have hWeak (i : Fin 4) : weakJet (u i) := by
    have h : (a i).val ∈ (X : Set Jet) := (a i).property
    rw [hX] at h
    exact h
  choose v hvRead hvBound using fun i => hCritical (u i).1 (u i).2 (hWeak i)
  have hVnorm : ‖v‖ ≤ C₁₂ * ‖u‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC₁₂.le (norm_nonneg u))).2
    intro i
    calc
      ‖v i‖ ≤ Cₛ * (‖(u i).1‖ + ∑ k : Fin 4, ‖(u i).2 k‖) := hvBound i
      _ ≤ Cₛ * (5 * ‖u‖) := mul_le_mul_of_nonneg_left (component_value_and_slopes_le u i) hCₛ.le
      _ = C₁₂ * ‖u‖ := by dsimp [C₁₂]; ring
  refine ⟨v, hvRead, hVnorm, ?_⟩
  intro M _ hM
  calc
    ‖u‖ + ‖v‖ ≤ ‖u‖ + C₁₂ * ‖u‖ := add_le_add le_rfl hVnorm
    _ = (1 + C₁₂) * ‖u‖ := by ring
    _ ≤ (1 + C₁₂) * ((2 * C) * (M * ‖δ‖ + ‖graphCurl u‖ + ‖graphValues u‖)) :=
      mul_le_mul_of_nonneg_left (hDensityNorm M hM) (by positivity)
    _ = _ := by ring

theorem the_same_actual_curved_normal_zero_p3_graph_has_its_critical_estimate : ExpectedSameActualMetricNormalZeroP3WithCriticalValues :=
  curved_p3_impl
    OriginalUnitBallNormalZeroP3GraphHasItsActualEstimate.the_same_unit_ball_normal_zero_p3_graph_has_its_actual_estimate


#print axioms the_same_p3_graph_absorbs_its_actual_metric_defect
#print axioms the_same_actual_curved_normal_zero_p3_graph_has_its_critical_estimate

end KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroP3GraphHasItsActualCriticalEstimate
