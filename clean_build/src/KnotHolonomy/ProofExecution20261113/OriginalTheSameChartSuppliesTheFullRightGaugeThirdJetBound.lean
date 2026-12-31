import KnotHolonomy.ProofExecution20261113.OriginalTheActualCurvatureSuppliesBothSignedTestsAfterTheSameRightGauge
import KnotHolonomy.ProofExecution20261113.OriginalRightGaugeEnergyAloneControlsEveryCutQuaternionJet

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
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (Gram flatPrincipal firstPairs)
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)
open Set Filter Metric MeasureTheory
open scoped ContDiff InnerProductSpace Classical _root_.Topology Matrix Matrix.Norms.Elementwise
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
  (StrongReadAt)
open OriginalTheActualCurvatureSuppliesBothSignedTestsAfterTheSameRightGauge
open OriginalRightGaugeEnergyAloneControlsEveryCutQuaternionJet

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameChartSuppliesTheFullRightGaugeThirdJetBound

theorem the_same_chart_supplies_the_full_right_gauge_third_jet_bound :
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
  (∀ K : Set E4, IsCompact K → K ⊆ V →
    ∃ An : ℕ → Fin 4 → E4 → Quaternion ℝ,
      (∀ n i, ContDiff ℝ ∞ (An n i)) ∧
      (∀ i, TendstoUniformlyOn (fun n => An n i) (A i) atTop K) ∧
      ∀ i j,
        (∀ n, MemLp (fun x => d i (An n j) x - a i j x) 2 (volume.restrict K)) ∧
        Tendsto (fun n => eLpNorm (fun x => d i (An n j) x - a i j x) 2
          (volume.restrict K)) atTop (𝓝 0)) →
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
  intro split normal Z U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀ d D J hflat C b coord hC
  obtain ⟨s, hs, _, p, _, hchart⟩ :=
    the_actual_curvature_supplies_both_signed_tests_after_the_same_right_gauge
      ε hε U hU x₀ hx G ρ B hG hpos hρ hB hG₀ hρ₀ hflat
  let G' := G ∘ p
  let ρ' := ρ ∘ p
  let B' := fun i => B i ∘ p
  let σ := fun i : Fin 4 => if i = 0 then ε else 1
  let e := fun (p : Fin 6) (i j : Fin 4) =>
    if i = pairFirst p ∧ j = pairSecond p then (1 : ℝ) else 0
  let c := fun (k : Fin 3) (i j : Fin 4) (x : E4) =>
    -(ε * e (firstPairs k) i j +
      ∑ q : Fin 6, physicalHodgeCoefficient (G' x) (firstPairs k) q * e q i j)
  let g := fun (i j : Fin 4) (x : E4) => ρ' x * (G' x)⁻¹ j i

  obtain ⟨hB', hσ, hP, hg, hc, hmove⟩ := hchart
  let U' := U ∩ Metric.ball x₀ s
  have hU' : IsOpen U' := hU.inter Metric.isOpen_ball
  have hx' : x₀ ∈ U' := ⟨hx, Metric.mem_ball_self hs⟩
  have hU'B : U' ⊆ Ball := fun _ hy => hUB hy.1
  obtain ⟨W, hW, hxW, hWU', r, hr, hrR, hsub,
      θ, hθ, hθc, hθone, hθs, K, hK, hKR, hK8, E, hE, solve⟩ :=
    right_gauge_third_jets split U' x₀ hU' hx' hU'B R₀ hR₀ hbox
      g c B' C b coord σ hg hc hB' hC hσ hP
  have hWU : W ⊆ U := fun _ hy => (hWU' hy).1
  have hWs : W ⊆ Metric.ball x₀ s := fun _ hy => (hWU' hy).2
  refine ⟨W, hW, hxW, hWU, r, hr, hrR, hsub,
    θ, hθ, hθc, hθone, hθs, K, hK, hKR, hK8, E, hE, ?_⟩

  -- The window and its constants are fixed before we remove the axis.
  -- There is no requirement that the centre lie in the punctured window.
  have hn : Continuous normal :=
    ((WithLp.prod_continuous_ofLp 2 (EuclideanSpace ℝ (Fin 2)) ℂ).comp
      split.continuous).snd
  have hZ : IsClosed Z := isClosed_eq hn continuous_const
  intro n r' Y hY hunit hmem R V A a μ hAn hJ hA w hw g₀ hweak he
  have hV : IsOpen V := hW.sdiff hZ
  have hVW : V ⊆ W := fun _ hy => hy.1
  have hVs : V ⊆ Metric.ball x₀ s := hVW.trans hWs
  have hVB : V ⊆ Ball := hVW.trans (hWU.trans hUB)
  have hmemV (i : Fin 4) : MemLp (r' i) 2 μ :=
    (hmem i).mono_measure (Measure.restrict_mono hVW le_rfl)
  have hYV : ContDiffOn ℝ 1 Y V := hY.mono hVW
  have hunitV (x : E4) (hxV : x ∈ V) : ‖Y x‖ = 1 := hunit x (hVW hxV)
  have hinterior := hmove V hV hVs A a hAn hJ hVB hA
  have htests := hinterior w r' hw hmemV hweak
  obtain ⟨_, _, _, _, hall⟩ :=
    htests Y (fun i => C i n) hYV hunitV he
  refine solve n r' Y hY hunit hmem ?_
  intro φ hφ hk hsφ
  exact (hall φ hφ hk hsφ).2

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
  (∀ K : Set E4, IsCompact K → K ⊆ V →
    ∃ An : ℕ → Fin 4 → E4 → Quaternion ℝ,
      (∀ n i, ContDiff ℝ ∞ (An n i)) ∧
      (∀ i, TendstoUniformlyOn (fun n => An n i) (A i) atTop K) ∧
      ∀ i j,
        (∀ n, MemLp (fun x => d i (An n j) x - a i j x) 2 (volume.restrict K)) ∧
        Tendsto (fun n => eLpNorm (fun x => d i (An n j) x - a i j x) 2
          (volume.restrict K)) atTop (𝓝 0)) →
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
      (eLpNorm (Q l j k i) 2 volume).toReal ≤ E * E₀ := the_same_chart_supplies_the_full_right_gauge_third_jet_bound

end KnotHolonomy.ProofExecution20261113.OriginalTheSameChartSuppliesTheFullRightGaugeThirdJetBound
