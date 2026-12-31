import KnotHolonomy.ProofExecution20261113.OriginalOneOffAxisTestRestrictsEveryWindowAndKeepsBothResidualScales
import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalRepresentativeTestsAllMovingWindowsBeforeContinuity

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000000

open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (Gram firstPairs)
local notation "E4" => OriginalCoulombSameFieldHasItsActualHigherWeakJets.E4
open Set Filter Metric MeasureTheory
open scoped ContDiff InnerProductSpace Classical _root_.Topology Matrix Matrix.Norms.Elementwise
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
  (StrongReadAt)
open private reindexRead from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames
open OriginalOneOffAxisTestRestrictsEveryWindowAndKeepsBothResidualScales

namespace KnotHolonomy.ProofExecution20261113.OriginalEverySelectedSubballKeepsTheMovingTestsAndTheWeightedEnergy

theorem every_selected_subball_keeps_the_moving_tests_and_the_weighted_energy :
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
    (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (_coord : (Fin 2 × Fin 2) ≃ Fin 4),
  (∀ j, StrongReadAt 3 x₀ (C j)) →
    ∀ (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (Y : ℕ → E4 → Quaternion ℝ)
      (A : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ)
      (w : ℕ → E4 → Quaternion ℝ),
    let E₀ := fun (W : Set E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
    let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
    let Phys := fun (W : Set E4) =>
      let V := W \ Z
      let μ := volume.restrict V
      (∀ n, ContDiffOn ℝ 1 (Y n) W ∧ (∀ x ∈ W, ‖Y n x‖ = 1) ∧
        (∀ i, MemLp (r' n i) 2 (volume.restrict W)) ∧
        (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
          ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
            weakSixLocalDirection O (A n j) (a n i j) i) ∧
        (∀ᵐ x ∂μ, ∀ k : Fin 3,
          J (a n) (A n) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
            ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q •
              J (a n) (A n) x (pairFirst q) (pairSecond q)) = 0) ∧
        (∀ i, ContinuousOn (A n i) V) ∧
        MemLp (w n) 2 μ ∧
        (∀ φ : E4 → Quaternion ℝ,
          ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
          (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
            (∫ x, ⟪w n x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
          (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0) ∧
        (∀ i x, x ∈ V → d i (Y n) x + C i n x * Y n x = Y n x * A n i x))
    Phys U →
    (∀ x ∈ U, 0 < ρ x) →
    (∀ n i, ContinuousOn (C i n) U) →
    (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (C i n z).re = 0) →
    ∀ M : ℝ, 0 ≤ M → (∀ n, E₀ U n ≤ M) →
    ∀ t : ℕ → ℝ,
    ((∀ n, t n = 1) ∨ (Tendsto (E₀ U) atTop (𝓝 0) ∧
      Tendsto (fun n => |t n| * E₀ U n) atTop (𝓝 0))) →
    ∀ (O : Set E4) (σ : ℕ → ℕ), O ⊆ U → StrictMono σ →
      let V := O \ Z
      let μ := volume.restrict V
      (∀ n, ContDiffOn ℝ 1 (Y (σ n)) O ∧ (∀ x ∈ O, ‖Y (σ n) x‖ = 1) ∧
        (∀ i, MemLp (r' (σ n) i) 2 (volume.restrict O)) ∧
        (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
          ∀ i j, MemLp (a (σ n) i j) 2 (volume.restrict O) ∧
            weakSixLocalDirection O (A (σ n) j) (a (σ n) i j) i) ∧
        (∀ᵐ x ∂μ, ∀ k : Fin 3,
          J (a (σ n)) (A (σ n)) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
            ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q •
              J (a (σ n)) (A (σ n)) x (pairFirst q) (pairSecond q)) = 0) ∧
        (∀ i, ContinuousOn (A (σ n) i) V) ∧
        MemLp (w (σ n)) 2 μ ∧
        (∀ φ : E4 → Quaternion ℝ,
          ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
          (∀ i, (∫ x, ⟪r' (σ n) i x, φ x⟫_ℝ ∂μ) +
            (∫ x, ⟪w (σ n) x, D (A (σ n)) B i φ x⟫_ℝ ∂μ) = 0) ∧
          (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' (σ n) i x, D (A (σ n)) B j φ x⟫_ℝ ∂μ) = 0) ∧
        (∀ i x, x ∈ V → d i (Y (σ n)) x + C i (σ n) x * Y (σ n) x = Y (σ n) x * A (σ n) i x)) ∧
      (∀ i, StrongReadAt 3 x₀ (fun n => C i (σ n))) ∧
      (∀ n, E₀ O (σ n) ≤ M) ∧
      ((∀ n, t (σ n) = 1) ∨
        (Tendsto (fun n => E₀ O (σ n)) atTop (𝓝 0) ∧
          Tendsto (fun n => |t (σ n)| * E₀ O (σ n)) atTop (𝓝 0))) := by
  intro split _ _ U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀
    _ _ _ hflat C b coord hC r' Y A a w E₀ _ _ hphys _ _ _ M _ hbound t ht
    O σ hOU hσ _ _
  obtain ⟨hO, hle⟩ :=
    (one_off_axis_test_restricts_every_window_and_keeps_both_residual_scales
      split U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀
      hflat C b coord hC r' Y A a w hphys).1 O hOU
  refine ⟨fun n => hO (σ n),
    fun i => reindexRead (hC i) σ (Or.inr hσ.tendsto_atTop),
    fun n => (hle (σ n)).trans (hbound (σ n)), ?_⟩
  rcases ht with h | ⟨hu, hw⟩
  · exact Or.inl (fun n => h (σ n))
  have hn (n : ℕ) : 0 ≤ E₀ O n := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hu' : Tendsto (E₀ O) atTop (𝓝 0) := squeeze_zero hn hle hu
  have hw' : Tendsto (fun n => |t n| * E₀ O n) atTop (𝓝 0) :=
    squeeze_zero (fun n => mul_nonneg (abs_nonneg _) (hn n))
      (fun n => mul_le_mul_of_nonneg_left (hle n) (abs_nonneg _)) hw
  exact Or.inr ⟨hu'.comp hσ.tendsto_atTop, hw'.comp hσ.tendsto_atTop⟩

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
    (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (_coord : (Fin 2 × Fin 2) ≃ Fin 4),
  (∀ j, StrongReadAt 3 x₀ (C j)) →
    ∀ (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (Y : ℕ → E4 → Quaternion ℝ)
      (A : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ)
      (w : ℕ → E4 → Quaternion ℝ),
    let E₀ := fun (W : Set E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
    let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
    let Phys := fun (W : Set E4) =>
      let V := W \ Z
      let μ := volume.restrict V
      (∀ n, ContDiffOn ℝ 1 (Y n) W ∧ (∀ x ∈ W, ‖Y n x‖ = 1) ∧
        (∀ i, MemLp (r' n i) 2 (volume.restrict W)) ∧
        (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
          ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
            weakSixLocalDirection O (A n j) (a n i j) i) ∧
        (∀ᵐ x ∂μ, ∀ k : Fin 3,
          J (a n) (A n) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
            ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q •
              J (a n) (A n) x (pairFirst q) (pairSecond q)) = 0) ∧
        (∀ i, ContinuousOn (A n i) V) ∧
        MemLp (w n) 2 μ ∧
        (∀ φ : E4 → Quaternion ℝ,
          ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
          (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
            (∫ x, ⟪w n x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
          (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0) ∧
        (∀ i x, x ∈ V → d i (Y n) x + C i n x * Y n x = Y n x * A n i x))
    Phys U →
    (∀ x ∈ U, 0 < ρ x) →
    (∀ n i, ContinuousOn (C i n) U) →
    (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (C i n z).re = 0) →
    ∀ M : ℝ, 0 ≤ M → (∀ n, E₀ U n ≤ M) →
    ∀ t : ℕ → ℝ,
    ((∀ n, t n = 1) ∨ (Tendsto (E₀ U) atTop (𝓝 0) ∧
      Tendsto (fun n => |t n| * E₀ U n) atTop (𝓝 0))) →
    ∀ (O : Set E4) (σ : ℕ → ℕ), O ⊆ U → StrictMono σ →
      let V := O \ Z
      let μ := volume.restrict V
      (∀ n, ContDiffOn ℝ 1 (Y (σ n)) O ∧ (∀ x ∈ O, ‖Y (σ n) x‖ = 1) ∧
        (∀ i, MemLp (r' (σ n) i) 2 (volume.restrict O)) ∧
        (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
          ∀ i j, MemLp (a (σ n) i j) 2 (volume.restrict O) ∧
            weakSixLocalDirection O (A (σ n) j) (a (σ n) i j) i) ∧
        (∀ᵐ x ∂μ, ∀ k : Fin 3,
          J (a (σ n)) (A (σ n)) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
            ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q •
              J (a (σ n)) (A (σ n)) x (pairFirst q) (pairSecond q)) = 0) ∧
        (∀ i, ContinuousOn (A (σ n) i) V) ∧
        MemLp (w (σ n)) 2 μ ∧
        (∀ φ : E4 → Quaternion ℝ,
          ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
          (∀ i, (∫ x, ⟪r' (σ n) i x, φ x⟫_ℝ ∂μ) +
            (∫ x, ⟪w (σ n) x, D (A (σ n)) B i φ x⟫_ℝ ∂μ) = 0) ∧
          (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' (σ n) i x, D (A (σ n)) B j φ x⟫_ℝ ∂μ) = 0) ∧
        (∀ i x, x ∈ V → d i (Y (σ n)) x + C i (σ n) x * Y (σ n) x = Y (σ n) x * A (σ n) i x)) ∧
      (∀ i, StrongReadAt 3 x₀ (fun n => C i (σ n))) ∧
      (∀ n, E₀ O (σ n) ≤ M) ∧
      ((∀ n, t (σ n) = 1) ∨
        (Tendsto (fun n => E₀ O (σ n)) atTop (𝓝 0) ∧
          Tendsto (fun n => |t (σ n)| * E₀ O (σ n)) atTop (𝓝 0))) := every_selected_subball_keeps_the_moving_tests_and_the_weighted_energy

end KnotHolonomy.ProofExecution20261113.OriginalEverySelectedSubballKeepsTheMovingTestsAndTheWeightedEnergy
