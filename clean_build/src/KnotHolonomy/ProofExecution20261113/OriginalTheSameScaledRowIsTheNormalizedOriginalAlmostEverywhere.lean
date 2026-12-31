import KnotHolonomy.ProofExecution20261113.OriginalOneBadPhysicalCenterAlreadyGivesTheTwoStrongNormalizedRows
import KnotHolonomy.ProofExecution20261113.OriginalBothMovingRegionsHaveOneAndTheSameScaledQuaternionRead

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
  (StrongReadAt local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation)
open OriginalASDEndHigherGraphAndPhysicalDecay (tailCutoff tailCutoff_contDiff)
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open OriginalOneBadPhysicalCenterAlreadyGivesTheTwoStrongNormalizedRows
open OriginalBothMovingRegionsHaveOneAndTheSameScaledQuaternionRead

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameScaledRowIsTheNormalizedOriginalAlmostEverywhere

private theorem normalizedUnit (v : Quaternion ℝ) (h : 5 / 32 ≤ ‖v‖ ^ 2) :
    ‖‖v‖⁻¹ • v‖ = 1 := by
  have hn : ‖v‖ ≠ 0 := by
    intro he
    rw [he] at h
    norm_num at h
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ hn]

theorem the_same_scaled_row_is_the_normalized_original_almost_everywhere :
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
    let R := fun (i : Fin 4) (n : ℕ) (x : E4) => r' n i x * (Y n x)⁻¹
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
    ∀ c : ℕ → ℝ,
    ((∀ n, c n = 1) ∨ (Tendsto (E₀ U) atTop (𝓝 0) ∧
      Tendsto (fun n => |c n| * E₀ U n) atTop (𝓝 0))) →
    (∀ n, ∀ᵐ z ∂volume.restrict U, ‖w n z * (Y n z)⁻¹‖ ≤ 2) →
    ∀ (j₀ L j : ℕ → ℕ), (∀ n, 0 < L n) →
    ((∀ n, j n < j₀ n) ∨ (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + L n ∧ c n = (L n : ℝ))) → Tendsto L atTop atTop →
    ∀ s : E4 → ℝ, ContDiffOn ℝ ∞ s U →
    MapsTo s U (Ioo (5 / 2 : ℝ) (129 / 32)) →
    ∀ X : Fin 4 → ℕ → E4 → Quaternion ℝ,
    ((∀ n, j₀ n ≤ j n ∧ j n < j₀ n + L n ∧ c n = (L n : ℝ)) →
      (∀ i, StrongReadAt 3 x₀ (X i)) ∧
      (∀ i, StrongReadAt 3 x₀ (fun n z => c n • X i n z)) ∧
      (∀ᶠ z in 𝓝 x₀, ∀ n i, C i n z = B i z + X i n z)) →
    let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
    let global_q := fun (n : ℕ) (t : ℝ) =>
      (∑ i ∈ Finset.range (L n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (L n : ℝ)
    let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
    let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
    let raw := fun n z => w n z * (Y n z)⁻¹
    (∀ n, ∀ᵐ z ∂volume.restrict U,
      5 / 32 ≤ ‖(1 - q n z) • raw n z + q n z • (1 : Quaternion ℝ)‖ ^ 2) →
    ∃ (ψ : ℕ → ℕ) (δ : ℝ) (P : ℕ → E4 → Quaternion ℝ)
      (α : Fin 4 → ℕ → E4 → Quaternion ℝ),
      StrictMono ψ ∧ 0 < δ ∧ Metric.ball x₀ δ ⊆ U ∧
      StrongWithRowsAt 3 x₀ P ∧ (∀ i, StrongReadAt 3 x₀ (α i)) ∧
      (∀ i, StrongReadAt 3 x₀ (fun n z => c (ψ n) • α i n z)) ∧
      ∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x₀ δ),
        let k := ψ n
        let v := (1 - q k z) • raw k z + q k z • (1 : Quaternion ℝ)
        let u := ‖v‖⁻¹ • v
        let row := fun i => (1 - q k z) • R i k z -
          q k z • X i k z + dq i k z • (1 - raw k z)
        P n z = u ∧ ‖P n z‖ = 1 ∧
        ∀ i, α i n z = -((‖v‖⁻¹ • (row i - ⟪u, row i⟫_ℝ • u)) * star u) := by
  intro split normal Z U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀
    d D J hflat C b coord hC r' Y A a w R E₀ g₀ Phys hphys hρpos hCc hre M hM hbound c hc hraw
    j₀ L j hL hj htop s hs hsU X hdata θ global_q q dq raw hmin
  obtain ⟨σ, δ, T, F, hσ, hδ, hδU, _, hTe, hF, _, _, _, hstrong⟩ :=
    one_bad_physical_center_already_gives_the_two_strong_normalized_rows
      split U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀
      hflat C b coord hC r' Y A a w hphys hρpos hCc hre M hM hbound c hc hraw
      j₀ L j hL hj htop s hs hsU X hdata hmin
  let V := fun n z => (1 - q (σ n) z) • F n z + q (σ n) z • (1 : Quaternion ℝ)
  let D' := fun i n z =>
    (1 - q (σ n) z) • T i n z - q (σ n) z • X i (σ n) z +
      dq i (σ n) z • (1 - F n z)
  let P := fun n z => ‖V n z‖⁻¹ • V n z
  let α := fun i n z =>
    -((‖V n z‖⁻¹ • (D' i n z - ⟪P n z, D' i n z⟫_ℝ • P n z)) * star (P n z))
  change ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrongWithRowsAt 3 x₀ (P ∘ τ) ∧
    (∀ i, StrongReadAt 3 x₀ (α i ∘ τ)) ∧
    (∀ i, StrongReadAt 3 x₀ (fun n z => c (σ (τ n)) • α i (τ n) z)) at hstrong
  obtain ⟨τ, hτ, hP, hα, hcα⟩ := hstrong
  refine ⟨σ ∘ τ, δ, P ∘ τ, fun i => α i ∘ τ, hσ.comp hτ, hδ, hδU, hP, hα, hcα, ?_⟩
  intro n
  have hle : (volume : Measure E4).restrict (Metric.ball x₀ δ) ≤ volume.restrict U :=
    Measure.restrict_mono hδU le_rfl
  have hrows : ∀ᵐ z ∂volume.restrict (Metric.ball x₀ δ),
      ∀ i, T i (τ n) z = r' (σ (τ n)) i z * (Y (σ (τ n)) z)⁻¹ :=
    ae_all_iff.mpr fun i => (hTe i (τ n)).2
  filter_upwards [(hF (τ n)).1, hrows, ae_mono hle (hmin (σ (τ n)))] with z hf hr hb
  change F (τ n) z = raw (σ (τ n)) z at hf
  let v := (1 - q (σ (τ n)) z) • raw (σ (τ n)) z + q (σ (τ n)) z • (1 : Quaternion ℝ)
  have hv : V (τ n) z = v := by
    unfold V v
    rw [hf]
  have hp : P (τ n) z = ‖v‖⁻¹ • v := by
    unfold P
    rw [hv]
  refine ⟨hp, ?_, ?_⟩
  · change ‖P (τ n) z‖ = 1
    rw [hp]
    exact normalizedUnit v hb
  · intro i
    dsimp only [Function.comp_apply, α, D']
    rw [hp, hv, hr i, hf]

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
    let R := fun (i : Fin 4) (n : ℕ) (x : E4) => r' n i x * (Y n x)⁻¹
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
    ∀ c : ℕ → ℝ,
    ((∀ n, c n = 1) ∨ (Tendsto (E₀ U) atTop (𝓝 0) ∧
      Tendsto (fun n => |c n| * E₀ U n) atTop (𝓝 0))) →
    (∀ n, ∀ᵐ z ∂volume.restrict U, ‖w n z * (Y n z)⁻¹‖ ≤ 2) →
    ∀ (j₀ L j : ℕ → ℕ), (∀ n, 0 < L n) →
    ((∀ n, j n < j₀ n) ∨ (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + L n ∧ c n = (L n : ℝ))) → Tendsto L atTop atTop →
    ∀ s : E4 → ℝ, ContDiffOn ℝ ∞ s U →
    MapsTo s U (Ioo (5 / 2 : ℝ) (129 / 32)) →
    ∀ X : Fin 4 → ℕ → E4 → Quaternion ℝ,
    ((∀ n, j₀ n ≤ j n ∧ j n < j₀ n + L n ∧ c n = (L n : ℝ)) →
      (∀ i, StrongReadAt 3 x₀ (X i)) ∧
      (∀ i, StrongReadAt 3 x₀ (fun n z => c n • X i n z)) ∧
      (∀ᶠ z in 𝓝 x₀, ∀ n i, C i n z = B i z + X i n z)) →
    let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
    let global_q := fun (n : ℕ) (t : ℝ) =>
      (∑ i ∈ Finset.range (L n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (L n : ℝ)
    let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
    let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
    let raw := fun n z => w n z * (Y n z)⁻¹
    (∀ n, ∀ᵐ z ∂volume.restrict U,
      5 / 32 ≤ ‖(1 - q n z) • raw n z + q n z • (1 : Quaternion ℝ)‖ ^ 2) →
    ∃ (ψ : ℕ → ℕ) (δ : ℝ) (P : ℕ → E4 → Quaternion ℝ)
      (α : Fin 4 → ℕ → E4 → Quaternion ℝ),
      StrictMono ψ ∧ 0 < δ ∧ Metric.ball x₀ δ ⊆ U ∧
      StrongWithRowsAt 3 x₀ P ∧ (∀ i, StrongReadAt 3 x₀ (α i)) ∧
      (∀ i, StrongReadAt 3 x₀ (fun n z => c (ψ n) • α i n z)) ∧
      ∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x₀ δ),
        let k := ψ n
        let v := (1 - q k z) • raw k z + q k z • (1 : Quaternion ℝ)
        let u := ‖v‖⁻¹ • v
        let row := fun i => (1 - q k z) • R i k z -
          q k z • X i k z + dq i k z • (1 - raw k z)
        P n z = u ∧ ‖P n z‖ = 1 ∧
        ∀ i, α i n z = -((‖v‖⁻¹ • (row i - ⟪u, row i⟫_ℝ • u)) * star u) := the_same_scaled_row_is_the_normalized_original_almost_everywhere

end KnotHolonomy.ProofExecution20261113.OriginalTheSameScaledRowIsTheNormalizedOriginalAlmostEverywhere
