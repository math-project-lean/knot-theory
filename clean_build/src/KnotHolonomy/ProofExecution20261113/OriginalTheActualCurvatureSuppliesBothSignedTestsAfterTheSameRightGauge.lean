import KnotHolonomy.ProofExecution20261113.OriginalTheSameChartGivesTheSignedCenterAndAllInteriorCurvatureTests
import KnotHolonomy.ProofExecution20261113.OriginalOneRightGaugeMovesEveryActualPositiveCurvatureTest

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
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open Set Filter Metric MeasureTheory
open scoped ContDiff InnerProductSpace Classical _root_.Topology Matrix Matrix.Norms.Elementwise
open OriginalTheSameChartGivesTheSignedCenterAndAllInteriorCurvatureTests
open OriginalOneRightGaugeMovesEveryActualPositiveCurvatureTest

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualCurvatureSuppliesBothSignedTestsAfterTheSameRightGauge

local notation "GaugeRow" => E4 → Quaternion ℝ

private def covariant
    (A B : Fin 4 → GaugeRow) (i : Fin 4) (φ : GaugeRow) (x : E4) : Quaternion ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) +
    B i x * φ x - φ x * A i x

-- Derivatives fall on the test.  Thus the retraction only needs to fix
-- values on V to preserve each of these two weak equations.
private theorem fixed_chart
    (V : Set E4) (p : E4 → E4) (hp : EqOn p id V)
    (G : E4 → Gram) (ρ : E4 → ℝ) (A B : Fin 4 → GaugeRow) :
    let B' := fun i => B i ∘ p
    let g := fun (i j : Fin 4) (x : E4) => ρ (p x) * (G (p x))⁻¹ j i
    let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
    (∀ i φ, EqOn (covariant A B' i φ) (covariant A B i φ) V) ∧
    (∀ i j, EqOn (g i j) (g₀ i j) V) := by
  intro B' g g₀
  constructor
  · intro i φ x hx
    have hx' : p x = x := hp hx
    have hBx : B' i x = B i x := congrArg (B i) hx'
    unfold covariant
    rw [hBx]
  · intro i j x hx
    exact congrArg (g₀ i j) (show p x = x from hp hx)

-- Transfer the metric contraction inside the integral. No interchange
-- between a sum and an integral, or extra integrability, is required.
private theorem metric_integral
    (V : Set E4) (hV : IsOpen V) (A B B' r : Fin 4 → GaugeRow)
    (g g₀ : Fin 4 → Fin 4 → E4 → ℝ)
    (hD : ∀ i φ, EqOn (covariant A B' i φ) (covariant A B i φ) V)
    (hg : ∀ i j, EqOn (g i j) (g₀ i j) V)
    (φ : GaugeRow) :
    let μ := volume.restrict V
    (∫ x, ∑ i, ∑ j, g i j x * ⟪r i x, covariant A B' j φ x⟫_ℝ ∂μ) =
    (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r i x, covariant A B j φ x⟫_ℝ ∂μ) := by
  intro μ
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) hV.measurableSet] with x hx
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hg i j hx, hD j φ hx]

private theorem two_interior_tests
    (V : Set E4) (hV : IsOpen V)
    (A B B' : Fin 4 → GaugeRow) (w : GaugeRow) (r : Fin 4 → GaugeRow)
    (g g₀ : Fin 4 → Fin 4 → E4 → ℝ)
    (hD : ∀ i φ, EqOn (covariant A B' i φ) (covariant A B i φ) V)
    (hg : ∀ i j, EqOn (g i j) (g₀ i j) V) :
    let μ := volume.restrict V
    (∀ φ : GaugeRow, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      (∀ i, (∫ x, ⟪r i x, φ x⟫_ℝ ∂μ) +
        (∫ x, ⟪w x, covariant A B i φ x⟫_ℝ ∂μ) = 0) ∧
      (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r i x, covariant A B j φ x⟫_ℝ ∂μ) = 0) →
    ∀ φ : GaugeRow, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      (∀ i, (∫ x, ⟪r i x, φ x⟫_ℝ ∂μ) +
        (∫ x, ⟪w x, covariant A B' i φ x⟫_ℝ ∂μ) = 0) ∧
      (∫ x, ∑ i, ∑ j, g i j x * ⟪r i x, covariant A B' j φ x⟫_ℝ ∂μ) = 0 := by
  intro μ hweak φ hφ hk hs
  obtain ⟨hfirst, hsecond⟩ := hweak φ hφ hk hs
  constructor
  · intro i
    have hpair :
        (∫ x, ⟪w x, covariant A B' i φ x⟫_ℝ ∂μ) =
        (∫ x, ⟪w x, covariant A B i φ x⟫_ℝ ∂μ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) hV.measurableSet] with x hx
      rw [hD i φ hx]
    rw [hpair]
    exact hfirst i
  · exact (metric_integral V hV A B B' r g g₀ hD hg φ).trans hsecond

-- The same right gauge is used in all three slots. The energy identities
-- and the two common tests can be read from the zero slot alone.
private theorem transport_family
    (V : Set E4) (hV : IsOpen V) (hball : V ⊆ Metric.ball (0 : E4) 1)
    (A B : Fin 4 → GaugeRow)
    (hA : ∀ i, ContinuousOn (A i) V) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (w : GaugeRow) (r : Fin 4 → GaugeRow)
    (g : Fin 4 → Fin 4 → E4 → ℝ) (c : Fin 3 → Fin 4 → Fin 4 → E4 → ℝ)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hc : ∀ k i j, ContDiff ℝ ∞ (c k i j)) :
    let μ := volume.restrict V
    MemLp w 2 μ → (∀ i, MemLp (r i) 2 μ) →
    (∀ φ : GaugeRow, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      (∀ i, (∫ x, ⟪r i x, φ x⟫_ℝ ∂μ) +
        (∫ x, ⟪w x, covariant A B i φ x⟫_ℝ ∂μ) = 0) ∧
      (∫ x, ∑ i, ∑ j, g i j x * ⟪r i x, covariant A B j φ x⟫_ℝ ∂μ) = 0) →
    (∀ (k : Fin 3) (φ : GaugeRow),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∑ i, ∑ j, ((∫ x, ⟪r i x, covariant A B j (fun z => c k i j z • φ z) x⟫_ℝ ∂μ) -
        ∫ x, ⟪r j x, covariant A B i (fun z => c k i j z • φ z) x⟫_ℝ ∂μ) = 0) →
  ∀ (Y : E4 → Quaternion ℝ) (C : Fin 4 → E4 → Quaternion ℝ),
  ContDiffOn ℝ 1 Y V → (∀ x ∈ V, ‖Y x‖ = 1) →
  (∀ i x, x ∈ V → fderiv ℝ Y x (EuclideanSpace.single i (1 : ℝ)) +
    C i x * Y x = Y x * A i x) →
  let W := fun x => w x * (Y x)⁻¹
  let R := fun i x => r i x * (Y x)⁻¹
  MemLp W 2 μ ∧ eLpNorm W 2 μ = eLpNorm w 2 μ ∧
  (∀ i, MemLp (R i) 2 μ ∧ eLpNorm (R i) 2 μ = eLpNorm (r i) 2 μ) ∧
  (∀ b : E4 → Quaternion ℝ,
    let b' := fun x => b x * (Y x)⁻¹
    eLpNorm (W - b') 2 μ = eLpNorm (w - b) 2 μ ∧
    ((∀ᵐ x ∂μ, ‖b x‖ = 1) → ∀ᵐ x ∂μ, ‖b' x‖ = 1)) ∧
  ∀ φ : E4 → Quaternion ℝ,
  ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
    (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂μ) +
      (∫ x, ⟪W x, covariant C B i φ x⟫_ℝ ∂μ) = 0) ∧
    ((∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, covariant C B j φ x⟫_ℝ ∂μ) = 0) ∧
    ∀ k : Fin 3,
      (∑ i, ∑ j, ((∫ x, ⟪R i x, covariant C B j (fun z => c k i j z • φ z) x⟫_ℝ ∂μ) -
        ∫ x, ⟪R j x, covariant C B i (fun z => c k i j z • φ z) x⟫_ℝ ∂μ) = 0) := by
  intro μ hw hr htwo hthird Y C hY hunit he W R
  have hBc (i : Fin 4) : ContinuousOn (B i) V := (hB i).continuous.continuousOn
  have hgc (i j : Fin 4) : ContinuousOn (g i j) V := (hg i j).continuous.continuousOn
  have move (k : Fin 3) :=
    one_right_gauge_moves_every_actual_positive_curvature_test
      V hV hball A B hA hBc w r hw hr g (c k) hgc (hc k)
      (fun φ hφ hk hs =>
        ⟨(htwo φ hφ hk hs).1, (htwo φ hφ hk hs).2, hthird k φ hφ hk hs⟩)
      Y C hY hunit he
  obtain ⟨hW, hnW, hR, hb, hzero⟩ := move 0
  refine ⟨hW, hnW, hR, hb, ?_⟩
  intro φ hφ hk hs
  obtain ⟨hfirst, hsecond, _⟩ := hzero φ hφ hk hs
  refine ⟨hfirst, hsecond, ?_⟩
  intro k
  obtain ⟨_, _, _, _, htests⟩ := move k
  exact (htests φ hφ hk hs).2.2

theorem the_actual_curvature_supplies_both_signed_tests_after_the_same_right_gauge :
∀ (ε : ℝ), |ε| = 1 →
  ∀ (U : Set E4), IsOpen U → ∀ x₀ ∈ U,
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
  ∃ s : ℝ, 0 < s ∧ closedBall x₀ s ⊆ U ∧
  ∃ p : E4 → E4, EqOn p id (ball x₀ s) ∧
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
  let P := fun (a j i : Fin 4) (x : E4) =>
    Fin.cases (-g i j x) (fun k => c k i j x - c k j i x) a
  (∀ i, ContDiff ℝ ∞ (B' i)) ∧
  (∀ i, |σ i| = 1) ∧
  (∀ a j i, P a j i x₀ = flatPrincipal a j i * σ j * σ i) ∧
  (∀ i j, ContDiff ℝ ∞ (g i j)) ∧
  (∀ k i j, ContDiff ℝ ∞ (c k i j)) ∧
  ∀ (V : Set E4), IsOpen V → V ⊆ ball x₀ s →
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
  V ⊆ Metric.ball (0 : E4) 1 →
  (∀ i, ContinuousOn (A i) V) →
  ∀ (w : E4 → Quaternion ℝ) (r : Fin 4 → E4 → Quaternion ℝ),
  MemLp w 2 μ → (∀ i, MemLp (r i) 2 μ) →
  let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
  (∀ φ : E4 → Quaternion ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
    (∀ i, (∫ x, ⟪r i x, φ x⟫_ℝ ∂μ) +
      (∫ x, ⟪w x, D A B i φ x⟫_ℝ ∂μ) = 0) ∧
    (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r i x, D A B j φ x⟫_ℝ ∂μ) = 0) →
  ∀ (Y : E4 → Quaternion ℝ) (C : Fin 4 → E4 → Quaternion ℝ),
  ContDiffOn ℝ 1 Y V → (∀ x ∈ V, ‖Y x‖ = 1) →
  (∀ i x, x ∈ V → d i Y x + C i x * Y x = Y x * A i x) →
  let W := fun x => w x * (Y x)⁻¹
  let R := fun i x => r i x * (Y x)⁻¹
  MemLp W 2 μ ∧ eLpNorm W 2 μ = eLpNorm w 2 μ ∧
  (∀ i, MemLp (R i) 2 μ ∧ eLpNorm (R i) 2 μ = eLpNorm (r i) 2 μ) ∧
  (∀ b : E4 → Quaternion ℝ,
    let b' := fun x => b x * (Y x)⁻¹
    eLpNorm (W - b') 2 μ = eLpNorm (w - b) 2 μ ∧
    ((∀ᵐ x ∂μ, ‖b x‖ = 1) → ∀ᵐ x ∂μ, ‖b' x‖ = 1)) ∧
  ∀ φ : E4 → Quaternion ℝ,
  ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
    (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂μ) +
      (∫ x, ⟪W x, D C B' i φ x⟫_ℝ ∂μ) = 0) ∧
    ((∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D C B' j φ x⟫_ℝ ∂μ) = 0) ∧
    ∀ k : Fin 3,
      (∑ i, ∑ j, ((∫ x, ⟪R i x, D C B' j (fun z => c k i j z • φ z) x⟫_ℝ ∂μ) -
        ∫ x, ⟪R j x, D C B' i (fun z => c k i j z • φ z) x⟫_ℝ ∂μ) = 0) := by
  intro ε hε U hU x₀ hx G ρ B hG hpos hρ hB hG₀ hρ₀ d D J hflat
  obtain ⟨s, hs, hsub, p, hp, hchart⟩ :=
    the_same_chart_gives_the_signed_center_and_all_interior_curvature_tests
      ε hε U hU x₀ hx G ρ B hG hpos hρ hB hG₀ hρ₀ hflat
  refine ⟨s, hs, hsub, p, hp, ?_⟩
  intro G' ρ' B' σ e c g P
  obtain ⟨hB', hσ, hP, hg, hc, hvalid⟩ := hchart
  refine ⟨hB', hσ, hP, hg, hc, ?_⟩
  intro V hV hVs A a μ hAn hJ hball hA w r hw hr g₀ hweak
  have hfix : EqOn p id V := by
    intro x hxV
    exact hp (hVs hxV)
  obtain ⟨hD, hmetric⟩ := fixed_chart V p hfix G ρ A B
  have htwo :=
    two_interior_tests V hV A B B' w r g g₀ hD hmetric hweak

  -- Supply the scalar-weighted skew tests from the signed ASD identity
  -- using exactly the metric G in hJ and the interior weak derivative r.
  have hfirst (i : Fin 4) (v : E4 → Quaternion ℝ)
      (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) (hsv : tsupport v ⊆ V) :
      (∫ x, ⟪r i x, v x⟫_ℝ ∂μ) + (∫ x, ⟪w x, D A B' i v x⟫_ℝ ∂μ) = 0 :=
    (htwo v hv hk hsv).1 i
  have tests := hvalid V hV hVs A a hAn hJ
  have hthird (k : Fin 3) (φ : E4 → Quaternion ℝ)
      (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hφs : tsupport φ ⊆ V) :
      ∑ i, ∑ j, ((∫ x, ⟪r i x, D A B' j (fun z => c k i j z • φ z) x⟫_ℝ ∂μ) -
        ∫ x, ⟪r j x, D A B' i (fun z => c k i j z • φ z) x⟫_ℝ ∂μ) = 0 := by
    have hskew := (tests k).2 w r hw hr hfirst
    exact hskew φ hφ hk hφs

  intro Y C hY hunit he
  exact transport_family V hV hball A B' hA hB' w r g c hg hc hw hr
    htwo hthird Y C hY hunit he

private theorem checkedExpected :
  ∀ (ε : ℝ), |ε| = 1 →
  ∀ (U : Set E4), IsOpen U → ∀ x₀ ∈ U,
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
  ∃ s : ℝ, 0 < s ∧ closedBall x₀ s ⊆ U ∧
  ∃ p : E4 → E4, EqOn p id (ball x₀ s) ∧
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
  let P := fun (a j i : Fin 4) (x : E4) =>
    Fin.cases (-g i j x) (fun k => c k i j x - c k j i x) a
  (∀ i, ContDiff ℝ ∞ (B' i)) ∧
  (∀ i, |σ i| = 1) ∧
  (∀ a j i, P a j i x₀ = flatPrincipal a j i * σ j * σ i) ∧
  (∀ i j, ContDiff ℝ ∞ (g i j)) ∧
  (∀ k i j, ContDiff ℝ ∞ (c k i j)) ∧
  ∀ (V : Set E4), IsOpen V → V ⊆ ball x₀ s →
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
  V ⊆ Metric.ball (0 : E4) 1 →
  (∀ i, ContinuousOn (A i) V) →
  ∀ (w : E4 → Quaternion ℝ) (r : Fin 4 → E4 → Quaternion ℝ),
  MemLp w 2 μ → (∀ i, MemLp (r i) 2 μ) →
  let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
  (∀ φ : E4 → Quaternion ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
    (∀ i, (∫ x, ⟪r i x, φ x⟫_ℝ ∂μ) +
      (∫ x, ⟪w x, D A B i φ x⟫_ℝ ∂μ) = 0) ∧
    (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r i x, D A B j φ x⟫_ℝ ∂μ) = 0) →
  ∀ (Y : E4 → Quaternion ℝ) (C : Fin 4 → E4 → Quaternion ℝ),
  ContDiffOn ℝ 1 Y V → (∀ x ∈ V, ‖Y x‖ = 1) →
  (∀ i x, x ∈ V → d i Y x + C i x * Y x = Y x * A i x) →
  let W := fun x => w x * (Y x)⁻¹
  let R := fun i x => r i x * (Y x)⁻¹
  MemLp W 2 μ ∧ eLpNorm W 2 μ = eLpNorm w 2 μ ∧
  (∀ i, MemLp (R i) 2 μ ∧ eLpNorm (R i) 2 μ = eLpNorm (r i) 2 μ) ∧
  (∀ b : E4 → Quaternion ℝ,
    let b' := fun x => b x * (Y x)⁻¹
    eLpNorm (W - b') 2 μ = eLpNorm (w - b) 2 μ ∧
    ((∀ᵐ x ∂μ, ‖b x‖ = 1) → ∀ᵐ x ∂μ, ‖b' x‖ = 1)) ∧
  ∀ φ : E4 → Quaternion ℝ,
  ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
    (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂μ) +
      (∫ x, ⟪W x, D C B' i φ x⟫_ℝ ∂μ) = 0) ∧
    ((∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D C B' j φ x⟫_ℝ ∂μ) = 0) ∧
    ∀ k : Fin 3,
      (∑ i, ∑ j, ((∫ x, ⟪R i x, D C B' j (fun z => c k i j z • φ z) x⟫_ℝ ∂μ) -
        ∫ x, ⟪R j x, D C B' i (fun z => c k i j z • φ z) x⟫_ℝ ∂μ) = 0) := the_actual_curvature_supplies_both_signed_tests_after_the_same_right_gauge

end KnotHolonomy.ProofExecution20261113.OriginalTheActualCurvatureSuppliesBothSignedTestsAfterTheSameRightGauge
