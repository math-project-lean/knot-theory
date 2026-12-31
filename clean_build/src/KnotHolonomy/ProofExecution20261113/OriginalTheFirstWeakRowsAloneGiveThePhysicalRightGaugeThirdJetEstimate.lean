import KnotHolonomy.ProofExecution20261113.OriginalOnlyTheFirstWeakRowsSupplyOneUniformInteriorCurvatureApproximation
import KnotHolonomy.ProofExecution20261113.OriginalTheSameChartSuppliesTheFullRightGaugeThirdJetBound

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (Gram firstPairs)
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)
open Set Filter Metric MeasureTheory
open scoped ContDiff InnerProductSpace Classical _root_.Topology Matrix Matrix.Norms.Elementwise
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
  (StrongReadAt)
open OriginalOnlyTheFirstWeakRowsSupplyOneUniformInteriorCurvatureApproximation
open OriginalTheSameChartSuppliesTheFullRightGaugeThirdJetBound

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFirstWeakRowsAloneGiveThePhysicalRightGaugeThirdJetEstimate

theorem the_first_weak_rows_alone_give_the_physical_right_gauge_third_jet_estimate :
∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (U : Set E4) (x₀ : E4), IsOpen U → x₀ ∈ U → U ⊆ Ball →
    ∀ R₀ : ℝ, 0 < R₀ →
    Metric.closedBall x₀ R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
∀ (ε : ℝ), |ε| = 1 →
  ∀ (G : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
  ContDiffOn ℝ ∞ G U → (∀ x ∈ U, (G x).PosDef) →
  ContDiffOn ℝ ∞ ρ U → (∀ i, ContDiffOn ℝ ∞ (B i) U) →
  G x₀ = 1 → ρ x₀ = 1 →
  let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ)
    (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
  let D := fun (C E : Fin 4 → E4 → Quaternion ℝ)
    (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
      d i v x + E i x * v x - v x * C i x
  let J := fun (z : Fin 4 → Fin 4 → E4 → Quaternion ℝ)
    (C : Fin 4 → E4 → Quaternion ℝ)
    (x : E4) (i j : Fin 4) =>
      z i j x - z j i x + C i x * C j x - C j x * C i x
  (∀ x ∈ U, ∀ i j, J (fun i j => d i (B j)) B x i j = 0) →
  ∀ (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (coord : (Fin 2 × Fin 2) ≃ Fin 4),
  (∀ j, StrongReadAt 3 x₀ (C j)) →
    ∃ W : Set E4, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
    ∃ r : ℝ, 0 < r ∧ 8 * r < R₀ ∧
    Metric.closedBall x₀ (8 * r) ⊆ W ∧
    ∃ θ : E4 → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    EqOn θ 1 (Metric.closedBall x₀ r) ∧
    tsupport θ ⊆ Metric.ball x₀ (2 * r) ∧
    ∃ K : Set E4, IsCompact K ∧ K ⊆ Metric.ball x₀ R₀ ∧
    K ⊆ Metric.closedBall x₀ (8 * r) ∧
    ∃ E : ℝ, 0 ≤ E ∧
    ∀ (n : ℕ) (r' : Fin 4 → E4 → Quaternion ℝ) (Y : E4 → Quaternion ℝ),
    ContDiffOn ℝ 1 Y W → (∀ x ∈ W, ‖Y x‖ = 1) →
    (∀ i, MemLp (r' i) 2 (volume.restrict W)) →
    let R := fun (i : Fin 4) (x : E4) => r' i x * (Y x)⁻¹
    let V := W \ Z
  ∀ (A : Fin 4 → E4 → Quaternion ℝ)
    (a : Fin 4 → Fin 4 → E4 → Quaternion ℝ),
  let μ := volume.restrict V
  (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
    ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧ weakSixLocalDirection O (A j) (a i j) i) →
  (∀ᵐ x ∂μ, ∀ k : Fin 3,
    J a A x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
      ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q •
        J a A x (pairFirst q) (pairSecond q)) = 0) →
  (∀ i, ContinuousOn (A i) V) →
  ∀ (w : E4 → Quaternion ℝ),
  MemLp w 2 μ →
  let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
  (∀ φ : E4 → Quaternion ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
    (∀ i, (∫ x, ⟪r' i x, φ x⟫_ℝ ∂μ) +
      (∫ x, ⟪w x, D A B i φ x⟫_ℝ ∂μ) = 0) ∧
    (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' i x, D A B j φ x⟫_ℝ ∂μ) = 0) →
  (∀ i x, x ∈ V → d i Y x + C i n x * Y x = Y x * A i x) →
    ∃ v : Fin 4 → E4 → C4,
    (∀ l x i, v l x i = (⟪b l, R (coord i) x⟫_ℝ : ℂ)) ∧
    let E₀ := ∑ i, (eLpNorm (r' i) 2 (volume.restrict W)).toReal
    let w₂ := fun (l : Fin 4) (x : E4) => θ x • v l x
    (∀ l, Function.support (w₂ l) ⊆ K ∧ MemLp (w₂ l) 2 volume ∧
      (eLpNorm (w₂ l) 2 volume).toReal ≤ E * E₀) ∧
  ∃ (U₁ : Fin 4 → Fin 4 → E4 → C4) (D₂ : Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
    (∀ l j, Function.support (U₁ l j) ⊆ K ∧ MemLp (U₁ l j) 2 volume ∧
      firstWeakJet (w₂ l) (U₁ l j) j ∧ (eLpNorm (U₁ l j) 2 volume).toReal ≤ E * E₀) ∧
    (∀ l j k, Function.support (D₂ l j k) ⊆ K ∧ MemLp (D₂ l j k) 2 volume ∧
      firstWeakJet (U₁ l j) (D₂ l j k) k ∧ (eLpNorm (D₂ l j k) 2 volume).toReal ≤ E * E₀) ∧
    ∀ l j k i, Function.support (Q l j k i) ⊆ K ∧ MemLp (Q l j k i) 2 volume ∧
      firstWeakJet (D₂ l j k) (Q l j k i) i ∧
      (eLpNorm (Q l j k i) 2 volume).toReal ≤ E * E₀ := by
  intro split normal Z U x₀ hU hx hUB R₀ hR₀ hbox
    ε hε G ρ B hG hpos hρ hB hG₀ hρ₀ d D J hflat C b coord hC
  obtain ⟨W, hW, hxW, hWU, r, hr, hrR, hsub,
      θ, hθ, hθc, hθone, hθs, K, hK, hKR, hK8, E, hE, solve⟩ :=
    the_same_chart_supplies_the_full_right_gauge_third_jet_bound
      split U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀
      hflat C b coord hC
  refine ⟨W, hW, hxW, hWU, r, hr, hrR, hsub,
    θ, hθ, hθc, hθone, hθs, K, hK, hKR, hK8, E, hE, ?_⟩
  intro n r' Y hY hunit hmem R V A a μ hrows hJ hA
  have hn : Continuous normal :=
    ((WithLp.prod_continuous_ofLp 2 (EuclideanSpace ℝ (Fin 2)) ℂ).comp
      split.continuous).snd
  have hZ : IsClosed Z := isClosed_eq hn continuous_const
  have hV : IsOpen V := hW.sdiff hZ
  have hVB : V ⊆ Ball := fun _ hy => hUB (hWU hy.1)
  refine solve n r' Y hY hunit hmem A a ?_ hJ hA
  intro L hL hLV
  -- Fix a sequence for each column. Its four derivative rows use the same index.
  have hcol (j : Fin 4) :=
    only_the_first_weak_rows_supply_one_uniform_interior_curvature_approximation
      (Quaternion ℝ) V hV hVB (A j) (fun i => a i j) (hA j)
      (fun O hO hc hsub i => hrows O hO hc hsub i j) L hL hLV
  let F := fun j => Classical.choose (hcol j)
  have hF (j : Fin 4) := Classical.choose_spec (hcol j)
  exact ⟨fun m j => F j m, fun m j => ((hF j).1 m).1,
    fun j => (hF j).2.1, fun i j => (hF j).2.2 i⟩

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (U : Set E4) (x₀ : E4), IsOpen U → x₀ ∈ U → U ⊆ Ball →
    ∀ R₀ : ℝ, 0 < R₀ →
    Metric.closedBall x₀ R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
∀ (ε : ℝ), |ε| = 1 →
  ∀ (G : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
  ContDiffOn ℝ ∞ G U → (∀ x ∈ U, (G x).PosDef) →
  ContDiffOn ℝ ∞ ρ U → (∀ i, ContDiffOn ℝ ∞ (B i) U) →
  G x₀ = 1 → ρ x₀ = 1 →
  let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ)
    (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
  let D := fun (C E : Fin 4 → E4 → Quaternion ℝ)
    (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
      d i v x + E i x * v x - v x * C i x
  let J := fun (z : Fin 4 → Fin 4 → E4 → Quaternion ℝ)
    (C : Fin 4 → E4 → Quaternion ℝ)
    (x : E4) (i j : Fin 4) =>
      z i j x - z j i x + C i x * C j x - C j x * C i x
  (∀ x ∈ U, ∀ i j, J (fun i j => d i (B j)) B x i j = 0) →
  ∀ (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (coord : (Fin 2 × Fin 2) ≃ Fin 4),
  (∀ j, StrongReadAt 3 x₀ (C j)) →
    ∃ W : Set E4, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
    ∃ r : ℝ, 0 < r ∧ 8 * r < R₀ ∧
    Metric.closedBall x₀ (8 * r) ⊆ W ∧
    ∃ θ : E4 → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    EqOn θ 1 (Metric.closedBall x₀ r) ∧
    tsupport θ ⊆ Metric.ball x₀ (2 * r) ∧
    ∃ K : Set E4, IsCompact K ∧ K ⊆ Metric.ball x₀ R₀ ∧
    K ⊆ Metric.closedBall x₀ (8 * r) ∧
    ∃ E : ℝ, 0 ≤ E ∧
    ∀ (n : ℕ) (r' : Fin 4 → E4 → Quaternion ℝ) (Y : E4 → Quaternion ℝ),
    ContDiffOn ℝ 1 Y W → (∀ x ∈ W, ‖Y x‖ = 1) →
    (∀ i, MemLp (r' i) 2 (volume.restrict W)) →
    let R := fun (i : Fin 4) (x : E4) => r' i x * (Y x)⁻¹
    let V := W \ Z
  ∀ (A : Fin 4 → E4 → Quaternion ℝ)
    (a : Fin 4 → Fin 4 → E4 → Quaternion ℝ),
  let μ := volume.restrict V
  (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
    ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧ weakSixLocalDirection O (A j) (a i j) i) →
  (∀ᵐ x ∂μ, ∀ k : Fin 3,
    J a A x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
      ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q •
        J a A x (pairFirst q) (pairSecond q)) = 0) →
  (∀ i, ContinuousOn (A i) V) →
  ∀ (w : E4 → Quaternion ℝ),
  MemLp w 2 μ →
  let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
  (∀ φ : E4 → Quaternion ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
    (∀ i, (∫ x, ⟪r' i x, φ x⟫_ℝ ∂μ) +
      (∫ x, ⟪w x, D A B i φ x⟫_ℝ ∂μ) = 0) ∧
    (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' i x, D A B j φ x⟫_ℝ ∂μ) = 0) →
  (∀ i x, x ∈ V → d i Y x + C i n x * Y x = Y x * A i x) →
    ∃ v : Fin 4 → E4 → C4,
    (∀ l x i, v l x i = (⟪b l, R (coord i) x⟫_ℝ : ℂ)) ∧
    let E₀ := ∑ i, (eLpNorm (r' i) 2 (volume.restrict W)).toReal
    let w₂ := fun (l : Fin 4) (x : E4) => θ x • v l x
    (∀ l, Function.support (w₂ l) ⊆ K ∧ MemLp (w₂ l) 2 volume ∧
      (eLpNorm (w₂ l) 2 volume).toReal ≤ E * E₀) ∧
  ∃ (U₁ : Fin 4 → Fin 4 → E4 → C4) (D₂ : Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
    (∀ l j, Function.support (U₁ l j) ⊆ K ∧ MemLp (U₁ l j) 2 volume ∧
      firstWeakJet (w₂ l) (U₁ l j) j ∧ (eLpNorm (U₁ l j) 2 volume).toReal ≤ E * E₀) ∧
    (∀ l j k, Function.support (D₂ l j k) ⊆ K ∧ MemLp (D₂ l j k) 2 volume ∧
      firstWeakJet (U₁ l j) (D₂ l j k) k ∧ (eLpNorm (D₂ l j k) 2 volume).toReal ≤ E * E₀) ∧
    ∀ l j k i, Function.support (Q l j k i) ⊆ K ∧ MemLp (Q l j k i) 2 volume ∧
      firstWeakJet (D₂ l j k) (Q l j k i) i ∧
      (eLpNorm (Q l j k i) 2 volume).toReal ≤ E * E₀ := the_first_weak_rows_alone_give_the_physical_right_gauge_third_jet_estimate

end KnotHolonomy.ProofExecution20261113.OriginalTheFirstWeakRowsAloneGiveThePhysicalRightGaugeThirdJetEstimate
