import KnotHolonomy.ProofExecution20261113.OriginalUnitBallNormalZeroGraphHasItsActualH1Estimate
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricCarriesItsActualFirstOrderNormalGraph

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate

abbrev E4 := S4StereographicMetric.E4
abbrev V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
abbrev Ball := Metric.ball (0 : E4) 1
abbrev ClosedBall := Metric.closedBall (0 : E4) 1
abbrev Sphere := ↥(Metric.sphere (0 : E4) 1)
def μ : Measure E4 := (volume : Measure E4).restrict Ball
def σ : Measure Sphere := (volume : Measure E4).toSphere
abbrev L := Lp V 2 μ
abbrev BoundaryLp := Lp V 2 σ
abbrev Jet := L × (Fin 4 → L)
abbrev FieldJet := Fin 4 → Jet
abbrev MetricField := E4 → Matrix (Fin 4) (Fin 4) ℝ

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

def euclideanEnergy (a : FieldJet) : Prop :=
  (∑ i : Fin 4, ‖(a i).1‖ ^ 2) + (∑ i : Fin 4, ∑ j : Fin 4, ‖(a j).2 i‖ ^ 2) ≤
    (70 : ℝ) * ((1 / 2 : ℝ) * (∑ i : Fin 4, ∑ j : Fin 4, ‖graphCurl a i j‖ ^ 2) +
      ‖graphDiv a‖ ^ 2)

def metricDelta (ρ : E4 → ℝ) (G : MetricField) (a : FieldJet) (x : E4) : V :=
  -(ρ x)⁻¹ • (∑ i : Fin 4, ∑ j : Fin 4,
    (fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis i) • (a j).1 x +
      G x i j • (a j).2 i x))

def ExpectedActualP2SupNormFromEnergy : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ a : FieldJet, euclideanEnergy a →
    ‖a‖ ≤ 24 * (‖graphDiv a‖ + ‖graphCurl a‖)

def ExpectedActualP2CurvedAbsorption : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (a c : FieldJet) (A η : ℝ),
    0 < A → 0 ≤ η → 49 * A * η ≤ 1 / 2 →
    euclideanEnergy c → ‖c - a‖ ≤ A * η * ‖a‖ →
    (∀ i j, ‖graphCurl c i j - graphCurl a i j‖ ≤ 2 * A * η * ‖a‖) →
    ‖a‖ ≤ 48 * (‖graphDiv c‖ + ‖graphCurl a‖)

def ExpectedSameActualMetricNormalZeroP2 : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∃ (X : Submodule ℝ Jet) (tr : X →L[ℝ] BoundaryLp),
    (X : Set Jet) = {a | weakJet a} ∧ IsClosed (X : Set Jet) ∧ CompleteSpace X ∧
    (∀ a b : X, a.val.1 = b.val.1 → a = b) ∧
    (∀ (a : X) (F : E4 → V), ContDiff ℝ ∞ F → HasCompactSupport F → agrees a.val F →
      (fun θ : Sphere => tr a θ) =ᵐ[σ] fun θ => F (θ : E4)) ∧
    (∀ a : X, ∃ (F : ℕ → E4 → V) (v : ℕ → X),
      (∀ m, ContDiff ℝ ∞ (F m) ∧ HasCompactSupport (F m) ∧ agrees (v m).val (F m)) ∧
        Tendsto v atTop (nhds a)) ∧
    ∃ A : ℝ, 0 < A ∧ ∀ g : MetricField,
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
        ∀ (η₀ η₁ : ℝ), 0 ≤ η₀ → 0 ≤ η₁ → 49 * A * (η₀ + η₁) ≤ 1 / 2 →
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
              ‖u‖ ≤ 48 * (‖graphDiv c‖ + ‖graphCurl u‖) ∧
              ∀ M : ℝ, 0 ≤ M → (∀ x ∈ ClosedBall, |ρ x| ≤ M) →
                ‖u‖ ≤ 48 * (M * ‖δ‖ + ‖graphCurl u‖)


set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_euclidean_graph_energy_controls_its_actual_maximum_norm :
    ExpectedActualP2SupNormFromEnergy := by
  dsimp only [ExpectedActualP2SupNormFromEnergy]
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro a hEnergy
  let D : ℝ := ‖graphDiv a‖
  let C : ℝ := ‖graphCurl a‖
  let R : ℝ := 24 * (D + C)
  have hD : 0 ≤ D := norm_nonneg (graphDiv a)
  have hC : 0 ≤ C := norm_nonneg (graphCurl a)
  have hR : 0 ≤ R := mul_nonneg (by norm_num) (add_nonneg hD hC)
  have hCurl (i j : Fin 4) : ‖graphCurl a i j‖ ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg (graphCurl a i j))
      ((norm_le_pi_norm (graphCurl a i) j).trans (norm_le_pi_norm (graphCurl a) i)) 2
  have hCurlSum : (∑ i : Fin 4, ∑ j : Fin 4, ‖graphCurl a i j‖ ^ 2) ≤ 16 * C ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, C ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hCurl i j
      _ = _ := by
        norm_num [Finset.sum_const, nsmul_eq_mul]
        ring
  have hTotal :
      (∑ i : Fin 4, ‖(a i).1‖ ^ 2) + (∑ i : Fin 4, ∑ j : Fin 4, ‖(a j).2 i‖ ^ 2) ≤ R ^ 2 := by
    change _ ≤ (24 * (D + C)) ^ 2
    change _ ≤ (70 : ℝ) * ((1 / 2 : ℝ) * (∑ i : Fin 4, ∑ j : Fin 4, ‖graphCurl a i j‖ ^ 2) + D ^ 2)
      at hEnergy
    nlinarith only [hEnergy, hCurlSum, sq_nonneg D, sq_nonneg C, mul_nonneg hD hC]
  have hValues (j : Fin 4) : ‖(a j).1‖ ^ 2 ≤ ∑ i : Fin 4, ‖(a i).1‖ ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg ‖(a i).1‖) (Finset.mem_univ j)
  have hJets (k j : Fin 4) : ‖(a j).2 k‖ ^ 2 ≤ ∑ i : Fin 4, ∑ l : Fin 4, ‖(a l).2 i‖ ^ 2 := by
    calc
      _ ≤ ∑ l : Fin 4, ‖(a l).2 k‖ ^ 2 :=
        Finset.single_le_sum (fun l _ => sq_nonneg ‖(a l).2 k‖) (Finset.mem_univ j)
      _ ≤ _ :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun l _ => sq_nonneg ‖(a l).2 i‖)
          (Finset.mem_univ k)
  have hV : 0 ≤ ∑ i : Fin 4, ‖(a i).1‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hJ : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, ‖(a j).2 i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  change ‖a‖ ≤ R
  apply (pi_norm_le_iff_of_nonneg hR).2
  intro j
  change max ‖(a j).1‖ ‖(a j).2‖ ≤ R
  refine max_le (le_of_sq_le_sq ((hValues j).trans ((le_add_of_nonneg_right hJ).trans hTotal)) hR) ?_
  apply (pi_norm_le_iff_of_nonneg hR).2
  intro k
  exact le_of_sq_le_sq ((hJets k j).trans ((le_add_of_nonneg_left hV).trans hTotal)) hR

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_p2_graph_absorbs_its_actual_metric_defect :
    ExpectedActualP2CurvedAbsorption := by
  dsimp only [ExpectedActualP2CurvedAbsorption]
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro a c A η hA hη hSmall hEnergy hClose hCurl
  have hCurlBound : ‖graphCurl c‖ ≤ ‖graphCurl a‖ + 2 * A * η * ‖a‖ := by
    have hNonneg : 0 ≤ ‖graphCurl a‖ + 2 * A * η * ‖a‖ := by positivity
    apply (pi_norm_le_iff_of_nonneg hNonneg).2
    intro i
    apply (pi_norm_le_iff_of_nonneg hNonneg).2
    intro j
    calc
      ‖graphCurl c i j‖ = ‖(graphCurl c i j - graphCurl a i j) + graphCurl a i j‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖graphCurl c i j - graphCurl a i j‖ + ‖graphCurl a i j‖ :=
        norm_add_le (graphCurl c i j - graphCurl a i j) (graphCurl a i j)
      _ ≤ 2 * A * η * ‖a‖ + ‖graphCurl a‖ :=
        add_le_add (hCurl i j)
          ((norm_le_pi_norm (graphCurl a i) j).trans (norm_le_pi_norm (graphCurl a) i))
      _ = _ := add_comm _ _
  have hC := the_same_euclidean_graph_energy_controls_its_actual_maximum_norm c hEnergy
  have hAsecond : ‖a‖ ≤ ‖c - a‖ + ‖c‖ := by
    calc
      ‖a‖ = ‖(a - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖a - c‖ + ‖c‖ := norm_add_le (a - c) c
      _ = _ := congrArg (fun t : ℝ => t + ‖c‖) (norm_sub_rev a c)
  have hAlgebra : ‖a‖ ≤ 24 * (‖graphDiv c‖ + ‖graphCurl a‖) + (49 * A * η) * ‖a‖ := by
    calc
      _ ≤ A * η * ‖a‖ + 24 * (‖graphDiv c‖ + ‖graphCurl c‖) :=
        hAsecond.trans (add_le_add hClose hC)
      _ ≤ A * η * ‖a‖ + 24 * (‖graphDiv c‖ + (‖graphCurl a‖ + 2 * A * η * ‖a‖)) := by
        gcongr
      _ = _ := by ring
  have hAbsorb := mul_le_mul_of_nonneg_right hSmall (norm_nonneg a)
  linarith only [hAlgebra, hAbsorb]

open private bounded_coefficient_mem_norm from KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricCarriesItsActualFirstOrderNormalGraph

set_option maxHeartbeats 1400000 in
private theorem density_divergence_representative
    (ρ : E4 → ℝ) (hρ : Continuous ρ) (hPos : ∀ x ∈ ClosedBall, 0 < ρ x)
    (D : L) (δg : E4 → V)
    (hSigned : (fun x : E4 => -D x) =ᵐ[μ] fun x => ρ x • δg x) :
    ∃ δ : L, (fun x : E4 => δ x) =ᵐ[μ] δg ∧
      ((fun x : E4 => -D x) =ᵐ[μ] fun x => ρ x • δ x) ∧
      ∀ M : ℝ, (∀ x ∈ ClosedBall, |ρ x| ≤ M) → ‖D‖ ≤ M * ‖δ‖ := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hMem : ∀ᵐ x ∂μ, x ∈ ClosedBall :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun _ hx => Metric.ball_subset_closedBall hx
  obtain ⟨x₀, hx₀, hMin⟩ := (isCompact_closedBall (0 : E4) 1).exists_isMinOn
    ⟨0, by simp⟩ hρ.continuousOn
  have hm : 0 < ρ x₀ := hPos x₀ hx₀
  have hInvBound : ∀ᵐ x ∂μ, |-(ρ x)⁻¹| ≤ (ρ x₀)⁻¹ := by
    filter_upwards [hMem] with x hx
    rw [abs_neg, abs_of_pos (inv_pos.mpr (hPos x hx))]
    exact inv_anti₀ hm (hMin hx)
  obtain ⟨hδ, _⟩ := bounded_coefficient_mem_norm (p := 2) (μ := μ)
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

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_actual_curved_normal_zero_graph_has_its_p2_bound :
    ExpectedSameActualMetricNormalZeroP2 := by
  dsimp only [ExpectedSameActualMetricNormalZeroP2]
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨X, tr, hX, hClosed, hComplete, hUnique, hTrace, hSmooth, _, _, _, _, hEnergy⟩ :=
    OriginalUnitBallNormalZeroGraphHasItsActualH1Estimate.the_same_unit_ball_normal_zero_graph_has_its_actual_h1_estimate
  change Submodule ℝ Jet at X
  refine ⟨X, tr, hX, hClosed, hComplete, hUnique, hTrace, hSmooth, ?_⟩
  obtain ⟨A, hA, hMetric⟩ :=
    OriginalUnitBallMetricCarriesItsActualFirstOrderNormalGraph.the_same_metric_carries_its_actual_first_order_normal_graph
      (2 : ℝ≥0∞) (Or.inl rfl) X tr hX hTrace hSmooth
  refine ⟨A, hA, ?_⟩
  intro g hg hPos
  obtain ⟨ρ, β, G, n, P, hρ, hβ, hG, hBulk, hNormal, hRows, hSigned, hError⟩ := hMetric g hg hPos
  refine ⟨ρ, β, G, n, P, hρ, hβ, hG, hBulk, hNormal, hRows, fun a => (hSigned a).2.2.2, ?_⟩
  intro η₀ η₁ hη₀ hη₁ hSmall hValue hDerivative a ha
  let u := graphRead a
  let c := graphRead (P a)
  have hEuclidean : euclideanEnergy c := hEnergy (P a) ((hSigned a).2.2.2.mpr ha)
  have hDefect := hError η₀ η₁ hη₀ hη₁ hValue hDerivative a
  have hClose : ‖c - u‖ ≤ A * (η₀ + η₁) * ‖u‖ := hDefect.1
  have hCurl (i j : Fin 4) :
      ‖graphCurl c i j - graphCurl u i j‖ ≤ 2 * A * (η₀ + η₁) * ‖u‖ :=
    hDefect.2 i j
  have hNorm : ‖u‖ ≤ 48 * (‖graphDiv c‖ + ‖graphCurl u‖) :=
    the_same_p2_graph_absorbs_its_actual_metric_defect u c A (η₀ + η₁)
      hA (add_nonneg hη₀ hη₁) hSmall hEuclidean hClose hCurl
  have hDivRead : (fun x : E4 => graphDiv c x) =ᵐ[μ] fun x => ∑ i : Fin 4, (P a i).val.2 i x :=
    Lp.coeFn_fun_finsetSum Finset.univ (fun i => (P a i).val.2 i)
  have hSign : (fun x : E4 => -(graphDiv c) x) =ᵐ[μ] fun x => ρ x • metricDelta ρ G u x :=
    (hDivRead.fun_comp Neg.neg).trans (hSigned a).1
  obtain ⟨δ, hRead, hScale, hDnorm⟩ := density_divergence_representative ρ hρ.continuous
    (fun x hx => (hBulk x hx).1) (graphDiv c) (metricDelta ρ G u) hSign
  refine ⟨δ, hRead, hScale, hNorm, fun M _ hM => hNorm.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add (hDnorm M hM) le_rfl) (by norm_num)

#print axioms the_same_euclidean_graph_energy_controls_its_actual_maximum_norm
#print axioms the_same_p2_graph_absorbs_its_actual_metric_defect
#print axioms the_same_actual_curved_normal_zero_graph_has_its_p2_bound

end KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate
