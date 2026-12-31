import KnotHolonomy.ProofExecution20261113.OriginalTheTwoSignedPhysicalProjectionsUseOneExactFlatPrincipal
import KnotHolonomy.ProofExecution20261113.OriginalTheActualFlatLeftAndAntiSelfDualRightRowsGiveEveryPositiveTest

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
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
open OriginalTheTwoSignedPhysicalProjectionsUseOneExactFlatPrincipal
open OriginalTheActualFlatLeftAndAntiSelfDualRightRowsGiveEveryPositiveTest
open MeasureTheory Filter
open scoped ContDiff InnerProductSpace Classical _root_.Topology Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSignedCurvatureProjectionSuppliesEveryMovingPositiveTest

theorem one_signed_curvature_projection_supplies_every_moving_positive_test :
∀ (ε : ℝ), |ε| = 1 →
  ∀ (G : E4 → Gram) (ρ : E4 → ℝ) (x₀ : E4),
  G x₀ = 1 → ρ x₀ = 1 →
  let σ := fun i : Fin 4 => if i = 0 then ε else 1
  let e := fun (p : Fin 6) (i j : Fin 4) =>
    if i = pairFirst p ∧ j = pairSecond p then (1 : ℝ) else 0
  let c := fun (k : Fin 3) (i j : Fin 4) (x : E4) =>
    -(ε * e (firstPairs k) i j +
      ∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q * e q i j)
  let g := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
  let P := fun (a j i : Fin 4) (x : E4) =>
    Fin.cases (-g i j x) (fun k => c k i j x - c k j i x) a
  (∀ q p, ContDiff ℝ ∞ (fun x => physicalHodgeCoefficient (G x) p q)) →
  (∀ i j, ContDiff ℝ ∞ (g i j)) →
  (∀ i, |σ i| = 1) ∧
  (∀ a j i, P a j i x₀ = flatPrincipal a j i * σ j * σ i) ∧
  (∀ i j, ContDiff ℝ ∞ (g i j)) ∧
  (∀ k i j, ContDiff ℝ ∞ (c k i j)) ∧
  ∀ (U : Set E4)
    (A B : Fin 4 → E4 → Quaternion ℝ)
    (a : Fin 4 → Fin 4 → E4 → Quaternion ℝ),
  IsOpen U → (∀ i, ContDiff ℝ ∞ (B i)) →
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
  let μ := volume.restrict U
  (∀ x ∈ U, ∀ i j, J (fun i j => d i (B j)) B x i j = 0) →
  (∀ K : Set E4, IsCompact K → K ⊆ U →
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
      ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
        (∫ x, ⟪r i x, v x⟫_ℝ ∂μ) + (∫ x, ⟪w x, D A B i v x⟫_ℝ ∂μ) = 0) →
    ∀ (φ : E4 → Quaternion ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    let ψ := fun (i j : Fin 4) x => q i j x • φ x
    ∑ i, ∑ j, ((∫ x, ⟪r i x, D A B j (ψ i j) x⟫_ℝ ∂μ) -
      ∫ x, ⟪r j x, D A B i (ψ i j) x⟫_ℝ ∂μ) = 0
  ∀ k : Fin 3, valid (c k) := by
  intro ε hε G ρ x₀ hG hρ σ e c g P hH hg
  obtain ⟨hσ, hP, hread⟩ :=
    the_two_signed_physical_projections_use_one_exact_flat_principal ε hε G ρ x₀ hG hρ
  have hc : ∀ k i j, ContDiff ℝ ∞ (c k i j) := by
    intro k i j
    have hsum : ContDiff ℝ ∞ (fun x =>
        ∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q * e q i j) :=
      ContDiff.sum (f := fun (q : Fin 6) (x : E4) =>
        physicalHodgeCoefficient (G x) (firstPairs k) q * e q i j)
        (fun q _ => (hH q (firstPairs k)).mul contDiff_const)
    have hterm : ContDiff ℝ ∞ (fun _ : E4 => ε * e (firstPairs k) i j) := contDiff_const
    exact (hterm.add hsum).neg
  refine ⟨hσ, hP, hg, hc, ?_⟩
  intro U A B a ho hB d D J μ hflat happ hp valid k
  have hz : ∀ᵐ x ∂μ, ∑ i, ∑ j, c k i j x • J a A x i j = 0 := by
    filter_upwards [hp] with x hx
    exact hread x k (J a A x) (hx k)
  exact (the_actual_flat_left_and_anti_self_dual_right_rows_give_every_positive_test
    U A B a (c k) ho hB (hc k) hflat happ hz).1

private theorem checkedExpected :
  ∀ (ε : ℝ), |ε| = 1 →
  ∀ (G : E4 → Gram) (ρ : E4 → ℝ) (x₀ : E4),
  G x₀ = 1 → ρ x₀ = 1 →
  let σ := fun i : Fin 4 => if i = 0 then ε else 1
  let e := fun (p : Fin 6) (i j : Fin 4) =>
    if i = pairFirst p ∧ j = pairSecond p then (1 : ℝ) else 0
  let c := fun (k : Fin 3) (i j : Fin 4) (x : E4) =>
    -(ε * e (firstPairs k) i j +
      ∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q * e q i j)
  let g := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
  let P := fun (a j i : Fin 4) (x : E4) =>
    Fin.cases (-g i j x) (fun k => c k i j x - c k j i x) a
  (∀ q p, ContDiff ℝ ∞ (fun x => physicalHodgeCoefficient (G x) p q)) →
  (∀ i j, ContDiff ℝ ∞ (g i j)) →
  (∀ i, |σ i| = 1) ∧
  (∀ a j i, P a j i x₀ = flatPrincipal a j i * σ j * σ i) ∧
  (∀ i j, ContDiff ℝ ∞ (g i j)) ∧
  (∀ k i j, ContDiff ℝ ∞ (c k i j)) ∧
  ∀ (U : Set E4)
    (A B : Fin 4 → E4 → Quaternion ℝ)
    (a : Fin 4 → Fin 4 → E4 → Quaternion ℝ),
  IsOpen U → (∀ i, ContDiff ℝ ∞ (B i)) →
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
  let μ := volume.restrict U
  (∀ x ∈ U, ∀ i j, J (fun i j => d i (B j)) B x i j = 0) →
  (∀ K : Set E4, IsCompact K → K ⊆ U →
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
      ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
        (∫ x, ⟪r i x, v x⟫_ℝ ∂μ) + (∫ x, ⟪w x, D A B i v x⟫_ℝ ∂μ) = 0) →
    ∀ (φ : E4 → Quaternion ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    let ψ := fun (i j : Fin 4) x => q i j x • φ x
    ∑ i, ∑ j, ((∫ x, ⟪r i x, D A B j (ψ i j) x⟫_ℝ ∂μ) -
      ∫ x, ⟪r j x, D A B i (ψ i j) x⟫_ℝ ∂μ) = 0
  ∀ k : Fin 3, valid (c k) := one_signed_curvature_projection_supplies_every_moving_positive_test

end KnotHolonomy.ProofExecution20261113.OriginalOneSignedCurvatureProjectionSuppliesEveryMovingPositiveTest
