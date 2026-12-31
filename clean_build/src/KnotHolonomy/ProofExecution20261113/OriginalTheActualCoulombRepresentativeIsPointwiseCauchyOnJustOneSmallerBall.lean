import KnotHolonomy.ProofExecution20261113.OriginalTheSameBoundedMovingReadingHasASingleCauchySubsequence
import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalGaugeReadsBothScalesOnTheVerySameWindow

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
open OriginalOnePhysicalGaugeReadsBothScalesOnTheVerySameWindow
open OriginalTheSameBoundedMovingReadingHasASingleCauchySubsequence
open private reindexRead from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames
open private boundThroughAxis from
  KnotHolonomy.ProofExecution20261113.OriginalTheRawMovingPhysicalPairSuppliesTheActualSubsequenceWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualCoulombRepresentativeIsPointwiseCauchyOnJustOneSmallerBall

/-- Work over abstract normed spaces so both operator spaces use the same
normed structures as the bilinear observation theorem. -/
private theorem backgroundApply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} {x : E4} (hU : IsOpen U) (hx : x ∈ U) (hUB : U ⊆ Ball)
    (A : E4 → E →L[ℝ] F) (f : ℕ → E4 → E)
    (hA : ContDiffOn ℝ ∞ A U) (hf : StrongReadAt 3 x f) :
    StrongReadAt 3 x (fun n z => A z (f n z)) := by
  obtain ⟨he, hc, _, _, hp⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 x (hUB hx)
  let S := ContinuousLinearMap.smulRightL ℝ ℝ (E →L[ℝ] F) (ContinuousLinearMap.id ℝ ℝ)
  have hs : ContDiff ℝ ∞ (fun a : E →L[ℝ] F => S a) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] F) (F := ℝ →L[ℝ] E →L[ℝ] F) S
  refine he _ _ (hp _ f U (fun z => S (A z)) (hc (1 : ℝ)) hf hU hx
    (hs.comp_contDiffOn hA)) ?_
  refine Eventually.of_forall fun z n => ?_
  change (1 : ℝ) • A z (f n z) = A z (f n z)
  exact one_smul ℝ _

/-- A smooth coefficient reads the constant scalar one. -/
private theorem backgroundRow {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} {x : E4} (hU : IsOpen U) (hx : x ∈ U)
    (hUB : U ⊆ Ball) (f : E4 → F) (hf : ContDiffOn ℝ ∞ f U) :
    StrongReadAt 3 x (fun _ => f) := by
  obtain ⟨he, hc, _, _, _⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 x (hUB hx)
  let S := ContinuousLinearMap.smulRightL ℝ ℝ F (ContinuousLinearMap.id ℝ ℝ)
  have hs : ContDiff ℝ ∞ (fun y : F => S y) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := F) (F := ℝ →L[ℝ] F) S
  refine he _ _ (backgroundApply hU hx hUB (fun z => S (f z)) _
    (hs.comp_contDiffOn hf) (hc (1 : ℝ))) ?_
  refine Eventually.of_forall fun z _ => ?_
  change (1 : ℝ) • f z = f z
  exact one_smul ℝ _

theorem the_actual_coulomb_representative_is_pointwise_cauchy_on_just_one_smaller_ball :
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
    ∀ t : ℕ → ℝ,
    ((∀ n, t n = 1) ∨ (Tendsto (E₀ U) atTop (𝓝 0) ∧
      Tendsto (fun n => |t n| * E₀ U n) atTop (𝓝 0))) →
    (∀ n, ∀ᵐ z ∂volume.restrict U, ‖w n z * (Y n z)⁻¹‖ ≤ 2) →
    ∃ (σ : ℕ → ℕ) (δ : ℝ) (T : Fin 4 → ℕ → E4 → Quaternion ℝ)
      (F : ℕ → E4 → Quaternion ℝ),
      StrictMono σ ∧ 0 < δ ∧ Metric.ball x₀ δ ⊆ U ∧
      (∀ i, StrongReadAt 3 x₀ (T i) ∧
        StrongReadAt 3 x₀ (fun n z => t (σ n) • T i n z)) ∧
      (∀ i n, Continuous (T i n) ∧
        T i n =ᵐ[volume.restrict (Metric.ball x₀ δ)] R i (σ n)) ∧
      (∀ n, F n =ᵐ[volume.restrict (Metric.ball x₀ δ)] (fun z => w (σ n) z * (Y (σ n) z)⁻¹) ∧
        ContDiffOn ℝ 1 (F n) (Metric.ball x₀ δ) ∧
        ∀ i z, z ∈ Metric.ball x₀ δ →
          d i (F n) z = T i n z - B i z * F n z + F n z * C i (σ n) z) ∧
      (∀ z ∈ Metric.ball x₀ δ, CauchySeq (fun n => F n z)) ∧
      (∀ n, ∀ z ∈ Metric.ball x₀ δ, ‖F n z‖ ≤ 2) ∧
      ∀ i, StrongReadAt 3 x₀ (C i ∘ σ) := by
  intro split normal Z U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀
    d D J hflat C b coord hC r' Y A a w R E₀ g₀ Phys hphys hρpos hCc hre M hM hbound t ht hraw
  obtain ⟨σ, δ, T, F, hσ, hδ, hδU, hread, hT, hF⟩ :=
    one_physical_gauge_reads_both_scales_on_the_very_same_window
      split U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀
      hflat C b coord hC r' Y A a w hphys hρpos hCc hre M hM hbound t ht
  have hb (n : ℕ) : ∀ z ∈ ball x₀ δ, ‖F n z‖ ≤ 2 :=
    boundThroughAxis U U (ball x₀ δ) isOpen_ball hδU rfl
      (F n) (fun z => w (σ n) z * (Y (σ n) z)⁻¹)
      (hF n).2.1.continuousOn (hF n).1 (hraw (σ n))
  have he : ∀ᶠ z in 𝓝 x₀, ∀ n i,
      d i (F n) z = T i n z - B i z * F n z + F n z * C i (σ n) z := by
    filter_upwards [ball_mem_nhds x₀ hδ] with z hz
    exact fun n i => (hF n).2.2 i z hz
  obtain ⟨s, hs, hsub, τ, hτ, hcauchy, _, _, hc, hr, htr, heq⟩ :=
    the_same_bounded_moving_reading_has_a_single_cauchy_subsequence
      x₀ (hUB hx) (ball x₀ δ) isOpen_ball (mem_ball_self hδ)
      (fun i _ => B i) (fun i n => C i (σ n)) T F
      (fun i => backgroundRow hU hx hUB (B i) (hB i))
      (fun i => reindexRead (hC i) σ (Or.inr hσ.tendsto_atTop))
      (fun i => (hread i).1) (fun n => (hF n).2.1)
      ⟨2, by norm_num, hb⟩ he (fun n => t (σ n)) (fun i => (hread i).2)
  have hball : ball x₀ s ⊆ ball x₀ δ := ball_subset_closedBall.trans hsub
  have hle : (volume : Measure E4).restrict (ball x₀ s) ≤ volume.restrict (ball x₀ δ) :=
    Measure.restrict_mono hball le_rfl
  refine ⟨σ ∘ τ, s, (fun i n => T i (τ n)), (fun n => F (τ n)),
    hσ.comp hτ, hs, hball.trans hδU, fun i => ⟨hr i, htr i⟩, ?_, ?_,
    fun z hz => hcauchy z (ball_subset_closedBall hz),
    fun n z hz => hb (τ n) z (hball hz), hc⟩
  · exact fun i n => ⟨(hT i (τ n)).1, ae_mono hle (hT i (τ n)).2⟩
  · intro n
    exact ⟨ae_mono hle (hF (τ n)).1, (hF (τ n)).2.1.mono hball,
      fun i z hz => heq z (ball_subset_closedBall hz) n i⟩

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
    ∀ t : ℕ → ℝ,
    ((∀ n, t n = 1) ∨ (Tendsto (E₀ U) atTop (𝓝 0) ∧
      Tendsto (fun n => |t n| * E₀ U n) atTop (𝓝 0))) →
    (∀ n, ∀ᵐ z ∂volume.restrict U, ‖w n z * (Y n z)⁻¹‖ ≤ 2) →
    ∃ (σ : ℕ → ℕ) (δ : ℝ) (T : Fin 4 → ℕ → E4 → Quaternion ℝ)
      (F : ℕ → E4 → Quaternion ℝ),
      StrictMono σ ∧ 0 < δ ∧ Metric.ball x₀ δ ⊆ U ∧
      (∀ i, StrongReadAt 3 x₀ (T i) ∧
        StrongReadAt 3 x₀ (fun n z => t (σ n) • T i n z)) ∧
      (∀ i n, Continuous (T i n) ∧
        T i n =ᵐ[volume.restrict (Metric.ball x₀ δ)] R i (σ n)) ∧
      (∀ n, F n =ᵐ[volume.restrict (Metric.ball x₀ δ)] (fun z => w (σ n) z * (Y (σ n) z)⁻¹) ∧
        ContDiffOn ℝ 1 (F n) (Metric.ball x₀ δ) ∧
        ∀ i z, z ∈ Metric.ball x₀ δ →
          d i (F n) z = T i n z - B i z * F n z + F n z * C i (σ n) z) ∧
      (∀ z ∈ Metric.ball x₀ δ, CauchySeq (fun n => F n z)) ∧
      (∀ n, ∀ z ∈ Metric.ball x₀ δ, ‖F n z‖ ≤ 2) ∧
      ∀ i, StrongReadAt 3 x₀ (C i ∘ σ) := the_actual_coulomb_representative_is_pointwise_cauchy_on_just_one_smaller_ball

end KnotHolonomy.ProofExecution20261113.OriginalTheActualCoulombRepresentativeIsPointwiseCauchyOnJustOneSmallerBall
