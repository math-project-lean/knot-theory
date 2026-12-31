import KnotHolonomy.ProofExecution20261113.OriginalTwoPhysicalScalesGiveOneActualNormalizedGaugeThroughTheAxis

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
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4)
open Set Filter Metric MeasureTheory
open scoped ContDiff InnerProductSpace Classical _root_.Topology Matrix Matrix.Norms.Elementwise
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
  (StrongReadAt)
open OriginalTwoPhysicalScalesGiveOneActualNormalizedGaugeThroughTheAxis
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSelectedStrongGaugeReadsTheRawFieldAndTheSameResidualAlmostEverywhere

private theorem recoverAtUnit
    (Y F w : Quaternion ℝ)
    (T R : Fin 4 → Quaternion ℝ)
    (hu : ‖Y‖ = 1)
    (hf : F = w * Y⁻¹)
    (ht : ∀ i, T i = R i * Y⁻¹)
    (hl : 1 / 2 ≤ ‖F‖) :
    F * Y = w ∧ (∀ i, T i * Y = R i) ∧ 1 / 2 ≤ ‖w‖ ∧
      (‖F‖⁻¹ • F) * Y = ‖w‖⁻¹ • w := by
  have hy : Y ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  have hfy : F * Y = w := by rw [hf, mul_assoc, inv_mul_cancel₀ hy, mul_one]
  have hn : ‖F‖ = ‖w‖ := by
    calc
      ‖F‖ = ‖F * Y‖ := by rw [norm_mul, hu, mul_one]
      _ = ‖w‖ := congrArg norm hfy
  refine ⟨hfy, ?_, hl.trans_eq hn, ?_⟩
  · intro i
    rw [ht i, mul_assoc, inv_mul_cancel₀ hy, mul_one]
  · rw [smul_mul_assoc, hfy, hn]

theorem the_selected_strong_gauge_reads_the_raw_field_and_the_same_residual_almost_everywhere :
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
  (∀ i z, z ∈ U → (B i z).re = 0) →
  (∀ n i z, z ∈ U → (C i n z).re = 0) →
    ∃ W : Set E4, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
    ∃ r : ℝ, 0 < r ∧ 8 * r < R₀ ∧
    Metric.closedBall x₀ (8 * r) ⊆ W ∧
    ∃ θ : E4 → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    EqOn θ 1 (Metric.closedBall x₀ r) ∧
    tsupport θ ⊆ Metric.ball x₀ (2 * r) ∧
    ∃ K : Set E4, IsCompact K ∧ K ⊆ Metric.ball x₀ R₀ ∧
    K ⊆ Metric.closedBall x₀ (8 * r) ∧
    ∃ E : ℝ, 0 ≤ E ∧
    ∀ (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (Y : ℕ → E4 → Quaternion ℝ)
      (A : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ)
      (w : ℕ → E4 → Quaternion ℝ),
    let R := fun (i : Fin 4) (n : ℕ) (x : E4) => r' n i x * (Y n x)⁻¹
    let E₀ := fun n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
    let V := W \ Z
    let μ := volume.restrict V
    let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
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
      (∀ i x, x ∈ V → d i (Y n) x + C i n x * Y n x = Y n x * A n i x)) →
    ∀ b : ℕ → E4 → Quaternion ℝ,
    (∀ n, (∀ᵐ z ∂μ, ‖b n z‖ = 1) ∧ MemLp (w n - b n) 2 μ) →
    Tendsto (fun n => (eLpNorm (w n - b n) 2 μ).toReal) atTop (𝓝 0) →
    ∀ t : ℕ → ℝ, Tendsto E₀ atTop (𝓝 0) →
    Tendsto (fun n => |t n| * E₀ n) atTop (𝓝 0) →
    ∃ T : Fin 4 → ℕ → E4 → Quaternion ℝ,
      (∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x₀ (r / 2)), ∀ j, T j n z = R j n z) ∧
      (∀ j n, Continuous (T j n)) ∧
      (∀ j, StrongReadAt 3 x₀ (T j)) ∧
      (∀ j, StrongReadAt 3 x₀ (fun n z => t n • T j n z)) ∧
        let W' := fun n z => w n z * (Y n z)⁻¹
        ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (F : ℕ → E4 → Quaternion ℝ) (δ : ℝ),
          0 < δ ∧ Metric.ball x₀ δ ⊆ Metric.ball x₀ (r / 2) ∧
          (∀ n, F n =ᵐ[volume.restrict (Metric.ball x₀ δ)] W' (σ n) ∧
            ContDiffOn ℝ 1 (F n) (Metric.ball x₀ δ) ∧
            ∀ z ∈ Metric.ball x₀ δ, 1 / 2 ≤ ‖F n z‖ ∧
              ∀ i, fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
                T i (σ n) z - B i z * F n z + F n z * C i (σ n) z) ∧
          (∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x₀ δ),
            F n z * Y (σ n) z = w (σ n) z ∧
            (∀ i, T i (σ n) z * Y (σ n) z = r' (σ n) i z) ∧
            1 / 2 ≤ ‖w (σ n) z‖ ∧
            (‖F n z‖⁻¹ • F n z) * Y (σ n) z = ‖w (σ n) z‖⁻¹ • w (σ n) z) ∧
          let L := fun n z => ‖F n z‖⁻¹
          let P := fun n z => L n z • F n z
          let α := fun (i : Fin 4) n z =>
            -((L n z • (T i (σ n) z - ⟪P n z, T i (σ n) z⟫_ℝ • P n z)) * star (P n z))
          (∀ n, ∀ z ∈ Metric.ball x₀ δ, ‖P n z‖ = 1) ∧
          StrongWithRowsAt 3 x₀ P ∧
          (∀ i, StrongReadAt 3 x₀ (α i)) ∧
          ∀ i, StrongReadAt 3 x₀ (fun n z => t (σ n) • α i n z) := by
  intro split normal Z U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀ d D J hflat C basis coord hC hBre hCre
  obtain ⟨W, hW, hxW, hWU, r, hr, hrR, hsub,
      θ, hθ, hθc, hθone, hθs, K, hK, hKR, hK8, E, hE, solve⟩ :=
    two_physical_scales_give_one_actual_normalized_gauge_through_the_axis
      split U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀
      hflat C basis coord hC hBre hCre
  refine ⟨W, hW, hxW, hWU, r, hr, hrR, hsub,
    θ, hθ, hθc, hθone, hθs, K, hK, hKR, hK8, E, hE, ?_⟩
  intro r' Y A a w R E₀ V μ g₀ hphysical b hb hlimb t hlim hscaled
  obtain ⟨T, heq, hcont, hT, htT, hread⟩ :=
    solve r' Y A a w hphysical b hb hlimb t hlim hscaled
  refine ⟨T, heq, hcont, hT, htT, ?_⟩
  intro W'
  obtain ⟨σ, hσ, F, δ, hδ, hδH, hF, hnormalized⟩ := hread
  refine ⟨σ, hσ, F, δ, hδ, hδH, hF, ?_, hnormalized⟩
  intro n
  have hsmall : r / 2 ≤ 8 * r := by linarith only [hr]
  have hHW : Metric.ball x₀ (r / 2) ⊆ W :=
    Metric.ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall hsmall).trans hsub)
  have hmem : ∀ᵐ z ∂volume.restrict (Metric.ball x₀ δ), z ∈ Metric.ball x₀ δ :=
    ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hres := ae_restrict_of_ae_restrict_of_subset hδH (heq (σ n))
  filter_upwards [hmem, (hF n).1, hres] with z hz hf ht
  exact recoverAtUnit (Y (σ n) z) (F n z) (w (σ n) z)
    (fun i => T i (σ n) z) (fun i => r' (σ n) i z)
    ((hphysical (σ n)).2.1 z (hHW (hδH hz))) hf ht ((hF n).2.2 z hz).1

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
  (∀ i z, z ∈ U → (B i z).re = 0) →
  (∀ n i z, z ∈ U → (C i n z).re = 0) →
    ∃ W : Set E4, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
    ∃ r : ℝ, 0 < r ∧ 8 * r < R₀ ∧
    Metric.closedBall x₀ (8 * r) ⊆ W ∧
    ∃ θ : E4 → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    EqOn θ 1 (Metric.closedBall x₀ r) ∧
    tsupport θ ⊆ Metric.ball x₀ (2 * r) ∧
    ∃ K : Set E4, IsCompact K ∧ K ⊆ Metric.ball x₀ R₀ ∧
    K ⊆ Metric.closedBall x₀ (8 * r) ∧
    ∃ E : ℝ, 0 ≤ E ∧
    ∀ (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (Y : ℕ → E4 → Quaternion ℝ)
      (A : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ)
      (w : ℕ → E4 → Quaternion ℝ),
    let R := fun (i : Fin 4) (n : ℕ) (x : E4) => r' n i x * (Y n x)⁻¹
    let E₀ := fun n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
    let V := W \ Z
    let μ := volume.restrict V
    let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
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
      (∀ i x, x ∈ V → d i (Y n) x + C i n x * Y n x = Y n x * A n i x)) →
    ∀ b : ℕ → E4 → Quaternion ℝ,
    (∀ n, (∀ᵐ z ∂μ, ‖b n z‖ = 1) ∧ MemLp (w n - b n) 2 μ) →
    Tendsto (fun n => (eLpNorm (w n - b n) 2 μ).toReal) atTop (𝓝 0) →
    ∀ t : ℕ → ℝ, Tendsto E₀ atTop (𝓝 0) →
    Tendsto (fun n => |t n| * E₀ n) atTop (𝓝 0) →
    ∃ T : Fin 4 → ℕ → E4 → Quaternion ℝ,
      (∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x₀ (r / 2)), ∀ j, T j n z = R j n z) ∧
      (∀ j n, Continuous (T j n)) ∧
      (∀ j, StrongReadAt 3 x₀ (T j)) ∧
      (∀ j, StrongReadAt 3 x₀ (fun n z => t n • T j n z)) ∧
        let W' := fun n z => w n z * (Y n z)⁻¹
        ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (F : ℕ → E4 → Quaternion ℝ) (δ : ℝ),
          0 < δ ∧ Metric.ball x₀ δ ⊆ Metric.ball x₀ (r / 2) ∧
          (∀ n, F n =ᵐ[volume.restrict (Metric.ball x₀ δ)] W' (σ n) ∧
            ContDiffOn ℝ 1 (F n) (Metric.ball x₀ δ) ∧
            ∀ z ∈ Metric.ball x₀ δ, 1 / 2 ≤ ‖F n z‖ ∧
              ∀ i, fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
                T i (σ n) z - B i z * F n z + F n z * C i (σ n) z) ∧
          (∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x₀ δ),
            F n z * Y (σ n) z = w (σ n) z ∧
            (∀ i, T i (σ n) z * Y (σ n) z = r' (σ n) i z) ∧
            1 / 2 ≤ ‖w (σ n) z‖ ∧
            (‖F n z‖⁻¹ • F n z) * Y (σ n) z = ‖w (σ n) z‖⁻¹ • w (σ n) z) ∧
          let L := fun n z => ‖F n z‖⁻¹
          let P := fun n z => L n z • F n z
          let α := fun (i : Fin 4) n z =>
            -((L n z • (T i (σ n) z - ⟪P n z, T i (σ n) z⟫_ℝ • P n z)) * star (P n z))
          (∀ n, ∀ z ∈ Metric.ball x₀ δ, ‖P n z‖ = 1) ∧
          StrongWithRowsAt 3 x₀ P ∧
          (∀ i, StrongReadAt 3 x₀ (α i)) ∧
          ∀ i, StrongReadAt 3 x₀ (fun n z => t (σ n) • α i n z) := the_selected_strong_gauge_reads_the_raw_field_and_the_same_residual_almost_everywhere

end KnotHolonomy.ProofExecution20261113.OriginalTheSelectedStrongGaugeReadsTheRawFieldAndTheSameResidualAlmostEverywhere
