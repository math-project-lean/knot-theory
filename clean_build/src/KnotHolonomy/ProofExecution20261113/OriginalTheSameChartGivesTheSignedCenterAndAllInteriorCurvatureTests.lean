import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothCollapseExtendsTheActualMetricDensityAndFlatRows
import KnotHolonomy.ProofExecution20261113.OriginalOneSignedCurvatureProjectionSuppliesEveryMovingPositiveTest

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
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open Set Filter Metric
open scoped ContDiff InnerProductSpace Classical _root_.Topology Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
open OriginalOneSmoothCollapseExtendsTheActualMetricDensityAndFlatRows
open OriginalOneSignedCurvatureProjectionSuppliesEveryMovingPositiveTest
open MeasureTheory

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameChartGivesTheSignedCenterAndAllInteriorCurvatureTests

theorem the_same_chart_gives_the_signed_center_and_all_interior_curvature_tests :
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
  let valid := fun (q : Fin 4 → Fin 4 → E4 → ℝ) =>
    (∀ᵐ x ∂μ, ∑ i, ∑ j, q i j x • J a A x i j = 0) ∧
    ∀ (w : E4 → Quaternion ℝ)
      (r : Fin 4 → E4 → Quaternion ℝ),
    MemLp w 2 μ → (∀ i, MemLp (r i) 2 μ) →
    (∀ (i : Fin 4) (v : E4 → Quaternion ℝ),
      ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ V →
        (∫ x, ⟪r i x, v x⟫_ℝ ∂μ) + (∫ x, ⟪w x, D A B' i v x⟫_ℝ ∂μ) = 0) →
    ∀ (φ : E4 → Quaternion ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
    let ψ := fun (i j : Fin 4) x => q i j x • φ x
    ∑ i, ∑ j, ((∫ x, ⟪r i x, D A B' j (ψ i j) x⟫_ℝ ∂μ) -
      ∫ x, ⟪r j x, D A B' i (ψ i j) x⟫_ℝ ∂μ) = 0
  ∀ k : Fin 3, valid (c k) := by
  intro ε hε U hU x₀ hx₀ G ρ B hG hpos hρ hB hG₀ hρ₀ d D J hflat
  obtain ⟨s, hs, hsub, p, _, _, hfix, hext⟩ :=
    one_smooth_collapse_extends_the_actual_metric_density_and_flat_rows U hU x₀ hx₀
  refine ⟨s, hs, hsub, p, hfix, ?_⟩
  intro G' ρ' B' σ e c g P
  obtain ⟨_, _, _, hH, hg, hB', hjet⟩ :=
    hext G ρ B hG hpos hρ hB

  have hcenter := hjet x₀ (mem_ball_self hs)
  have hG₀' : G' x₀ = 1 := hcenter.1.trans hG₀
  have hρ₀' : ρ' x₀ = 1 := hcenter.2.1.trans hρ₀
  obtain ⟨hσ, hP, hg', hc, htests⟩ :=
    one_signed_curvature_projection_supplies_every_moving_positive_test
      ε hε G' ρ' x₀ hG₀' hρ₀' hH hg
  refine ⟨hB', hσ, hP, hg', hc, ?_⟩

  intro V hV hVs A a μ happ hproj
  have hflat' : ∀ x ∈ V, ∀ i j,
      J (fun i j => d i (B' j)) B' x i j = 0 := by
    intro x hx i j
    have hball := hVs hx
    have hxU : x ∈ U := hsub (ball_subset_closedBall hball)
    have hjets : ∀ k, B' k x = B k x ∧
        fderiv ℝ (B' k) x = fderiv ℝ (B k) x :=
      (hjet x hball).2.2.1
    have hd : ∀ l k, d l (B' k) x = d l (B k) x := by
      intro l k
      exact congrArg (fun L : E4 →L[ℝ] Quaternion ℝ =>
        L (EuclideanSpace.single l (1 : ℝ))) (hjets k).2
    change d i (B' j) x - d j (B' i) x +
      B' i x * B' j x - B' j x * B' i x = 0
    rw [hd i j, hd j i, (hjets i).1, (hjets j).1]
    exact hflat x hxU i j

  have hproj' : ∀ᵐ x ∂μ, ∀ k : Fin 3,
      J a A x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
        ε • (∑ q : Fin 6, physicalHodgeCoefficient (G' x) (firstPairs k) q •
          J a A x (pairFirst q) (pairSecond q)) = 0 := by
    filter_upwards [hproj, ae_restrict_mem (μ := volume) hV.measurableSet] with x hx hxV
    have hvalue : G' x = G x := (hjet x (hVs hxV)).1
    rw [hvalue]
    exact hx
  exact htests V A B' a hV hB' hflat' happ hproj'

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
  let valid := fun (q : Fin 4 → Fin 4 → E4 → ℝ) =>
    (∀ᵐ x ∂μ, ∑ i, ∑ j, q i j x • J a A x i j = 0) ∧
    ∀ (w : E4 → Quaternion ℝ)
      (r : Fin 4 → E4 → Quaternion ℝ),
    MemLp w 2 μ → (∀ i, MemLp (r i) 2 μ) →
    (∀ (i : Fin 4) (v : E4 → Quaternion ℝ),
      ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ V →
        (∫ x, ⟪r i x, v x⟫_ℝ ∂μ) + (∫ x, ⟪w x, D A B' i v x⟫_ℝ ∂μ) = 0) →
    ∀ (φ : E4 → Quaternion ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
    let ψ := fun (i j : Fin 4) x => q i j x • φ x
    ∑ i, ∑ j, ((∫ x, ⟪r i x, D A B' j (ψ i j) x⟫_ℝ ∂μ) -
      ∫ x, ⟪r j x, D A B' i (ψ i j) x⟫_ℝ ∂μ) = 0
  ∀ k : Fin 3, valid (c k) := the_same_chart_gives_the_signed_center_and_all_interior_curvature_tests

end KnotHolonomy.ProofExecution20261113.OriginalTheSameChartGivesTheSignedCenterAndAllInteriorCurvatureTests
