import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalGaugeReadsBothScalesOnTheVerySameWindow
import KnotHolonomy.ProofExecution20261113.OriginalTheActualContinuousGaugeIsEventuallyBetweenHalfAndTwoOnOneBall
import KnotHolonomy.ProofExecution20261113.OriginalOneActualOffAxisFirstTestRecoversTheGaugeWithoutUnitComparison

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
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)
open Set Filter Metric MeasureTheory
open scoped ContDiff InnerProductSpace Classical _root_.Topology Matrix Matrix.Norms.Elementwise
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalOnePhysicalGaugeReadsBothScalesOnTheVerySameWindow
open OriginalTheActualContinuousGaugeIsEventuallyBetweenHalfAndTwoOnOneBall

namespace KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalTestsGiveTheSameStrongWordAndOneLowerBound

open private reindexReading from
  KnotHolonomy.ProofExecution20261113.OriginalOneActualOffAxisFirstTestRecoversTheGaugeWithoutUnitComparison

/-- Work over abstract normed spaces so both operator spaces use the same
normed structures as the bilinear observation theorem. -/
private theorem smoothReading {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set E4) (hU : IsOpen U) (h0 : (0 : E4) ∈ U) (hUB : U ⊆ Ball)
    (A : E4 → E →L[ℝ] F) (f : ℕ → E4 → E)
    (hA : ContDiffOn ℝ ∞ A U) (hf : StrongReadAt 3 0 f) :
    StrongReadAt 3 0 (fun n z => A z (f n z)) := by
  obtain ⟨he, hc, _, _, hp⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 0 (hUB h0)
  let S := ContinuousLinearMap.smulRightL ℝ ℝ (E →L[ℝ] F) (ContinuousLinearMap.id ℝ ℝ)
  have hs : ContDiff ℝ ∞ (fun a : E →L[ℝ] F => S a) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] F) (F := ℝ →L[ℝ] E →L[ℝ] F) S
  refine he _ _ (hp _ f U (fun z => S (A z)) (hc (1 : ℝ)) hf hU h0
    (hs.comp_contDiffOn hA)) ?_
  refine Eventually.of_forall fun z n => ?_
  change (1 : ℝ) • A z (f n z) = A z (f n z)
  exact one_smul ℝ _

/-- A smooth coefficient reads the constant scalar one. -/
private theorem fixedReading {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set E4) (hU : IsOpen U) (h0 : (0 : E4) ∈ U)
    (hUB : U ⊆ Ball) (f : E4 → F) (hf : ContDiffOn ℝ ∞ f U) :
    StrongReadAt 3 0 (fun _ => f) := by
  obtain ⟨he, hc, _, _, _⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 0 (hUB h0)
  let S := ContinuousLinearMap.smulRightL ℝ ℝ F (ContinuousLinearMap.id ℝ ℝ)
  have hs : ContDiff ℝ ∞ (fun y : F => S y) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := F) (F := ℝ →L[ℝ] F) S
  refine he _ _ (smoothReading U hU h0 hUB (fun z => S (f z)) _
    (hs.comp_contDiffOn hf) (hc (1 : ℝ))) ?_
  refine Eventually.of_forall fun z _ => ?_
  change (1 : ℝ) • f z = f z
  exact one_smul ℝ _

/-- The comparison error can be restricted after selecting a subsequence.
The upper bound is finite on the original measure at each index. -/
private theorem restrictError
    (μ ν : Measure E4) (hν : ν ≤ μ) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (w b : ℕ → E4 → Quaternion ℝ)
    (hb : ∀ n, MemLp (w n - b n) 2 μ)
    (hl : Tendsto (fun n => (eLpNorm (w n - b n) 2 μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun n => (eLpNorm (w (σ n) - b (σ n)) 2 ν).toReal) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => (eLpNorm (w (σ n) - b (σ n)) 2 μ).toReal)
      atTop (𝓝 0) := hl.comp hσ.tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => ENNReal.toReal_nonneg) ?_
  exact fun n => ENNReal.toReal_mono (hb (σ n)).eLpNorm_lt_top.ne
    (eLpNorm_mono_measure _ hν)

/-- Reuse the already selected fields on the open ball. The common closed
ball may depend on the comparison, but the sequence and its scale do not. -/
private theorem recoverBounds
    (U : Set E4) (hU : IsOpen U) (h0 : (0 : E4) ∈ U) (hUB : U ⊆ Ball)
    (μ : Measure E4) (hμ : μ = volume.restrict U)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (δ : ℝ) (hδ : 0 < δ)
    (hδU : Metric.ball (0 : E4) δ ⊆ U)
    (B : Fin 4 → E4 → Quaternion ℝ)
    (C T' : Fin 4 → ℕ → E4 → Quaternion ℝ)
    (F Y w b : ℕ → E4 → Quaternion ℝ) (t : ℕ → ℝ)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) U)
    (hC : ∀ i, StrongReadAt 3 0 (C i))
    (hread : ∀ i, StrongReadAt 3 0 (T' i) ∧
      StrongReadAt 3 0 (fun n z => t (σ n) • T' i n z))
    (hY : ∀ n, ContDiffOn ℝ 1 (Y n) U ∧ ∀ z ∈ U, ‖Y n z‖ = 1)
    (hw : ∀ n, MemLp (w n) 2 μ)
    (hF : ∀ n, F n =ᵐ[volume.restrict (Metric.ball (0 : E4) δ)]
        (fun z => w (σ n) z * (Y (σ n) z)⁻¹) ∧
      ContDiffOn ℝ 1 (F n) (Metric.ball 0 δ) ∧
      ∀ i z, z ∈ Metric.ball 0 δ →
        fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
          T' i n z - B i z * F n z + F n z * C i (σ n) z)
    (hb : ∀ n, (∀ᵐ z ∂μ, ‖b n z‖ = 1) ∧ MemLp (w n - b n) 2 μ)
    (hl : Tendsto (fun n => (eLpNorm (w n - b n) 2 μ).toReal) atTop (𝓝 0)) :
    ∃ r K : ℝ,
          0 < r ∧ 0 ≤ K ∧ Metric.closedBall (0 : E4) r ⊆ Metric.ball 0 δ ∧
          (∀ n z, z ∈ Metric.closedBall 0 r →
            ‖fderiv ℝ (F n) z‖ ≤ K ∧ ∀ i, ‖t (σ n) • T' i n z‖ ≤ K) ∧
          (∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall 0 r,
            |‖F n z‖ - 1| < 1 / 4 ∧ 1 / 2 ≤ ‖F n z‖ ∧ ‖F n z‖ ≤ 2) := by
  let ν := (volume : Measure E4).restrict (Metric.ball 0 δ)
  have hν : ν ≤ μ := by
    rw [hμ]
    exact Measure.restrict_mono hδU le_rfl
  have herr := restrictError μ ν hν σ hσ w b (fun n => (hb n).2) hl
  refine the_actual_continuous_gauge_is_eventually_between_half_and_two_on_one_ball
    0 (Metric.ball 0 δ) Metric.isOpen_ball (Metric.mem_ball_self hδ)
    (fun i _ => B i) (fun i n => C i (σ n)) T' F
    (w ∘ σ) (b ∘ σ) (Y ∘ σ) (t ∘ σ)
    (fun i => fixedReading U hU h0 hUB (B i) (hB i))
    (fun i => reindexReading hσ (hC i))
    (fun i => (hread i).1) (fun i => (hread i).2) ?_ herr
  intro n
  exact ⟨(hF n).2.1, (hY (σ n)).1.mono hδU,
    fun z hz => (hY (σ n)).2 z (hδU hz), (hF n).1,
    (hw (σ n)).mono_measure hν, (hb (σ n)).1.filter_mono (ae_mono hν),
    (hb (σ n)).2.mono_measure hν, (hF n).2.2⟩

theorem both_physical_tests_give_the_same_strong_word_and_one_lower_bound :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let normal := fun x : E4 => (WithLp.ofLp (split x)).2
    let Z := {x : E4 | normal x = 0}
    ∀ (U T : Set E4), IsOpen U → (0 : E4) ∈ U → U ⊆ T → T ⊆ Ball →
    ∀ R₀ : ℝ, 0 < R₀ →
    Metric.closedBall (0 : E4) R₀ ⊆
      {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    ∀ ε : ℝ, |ε| = 1 →
    ∀ (H : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
      ContDiffOn ℝ ∞ H T → (∀ x ∈ T, (H x).PosDef) →
      ContDiffOn ℝ ∞ ρ T → (∀ x ∈ T, 0 < ρ x) →
      (∀ i, ContDiffOn ℝ ∞ (B i) T) → (∀ i z, z ∈ T → (B i z).re = 0) →
      H 0 = 1 → ρ 0 = 1 →
      let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ) (x : E4) =>
        fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
      let D := fun (A : Fin 4 → E4 → Quaternion ℝ)
        (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
          d i v x + B i x * v x - v x * A i x
      (∀ x ∈ T, ∀ i j,
        d i (B j) x - d j (B i) x + B i x * B j x - B j x * B i x = 0) →
      ∀ (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
        (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
        (_coord : (Fin 2 × Fin 2) ≃ Fin 4)
        (Aq : ℕ → Fin 4 → E4 → Quaternion ℝ) (Y : ℕ → E4 → Quaternion ℝ),
      (∀ j, StrongReadAt 3 0 (C j)) →
      (∀ n j, ContinuousOn (Aq n j) T ∧ ContinuousOn (C j n) T ∧
        ∀ z ∈ T, (C j n z).re = 0) →
      (∀ n, ContDiffOn ℝ 1 (Y n) T ∧ ∀ z ∈ T,
        ‖Y n z‖ = 1 ∧ ∀ j, d j (Y n) z + C j n z * Y n z = Y n z * Aq n j z) →
      (∀ n, ∃ a : Fin 4 → Fin 4 → E4 → Quaternion ℝ,
        let R := fun z i j =>
          a i j z - a j i z + Aq n i z * Aq n j z - Aq n j z * Aq n i z
        (∀ O : Set E4, IsOpen O → O ⊆ T →
          ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
            weakSixLocalDirection O (Aq n j) (a i j) i) ∧
        (∀ᵐ z ∂(volume.restrict T), ∀ p : Fin 6,
          R z (pairFirst p) (pairSecond p) +
            ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q •
              R z (pairFirst q) (pairSecond q)) = 0)) →
      ∀ (r' : ℕ → Fin 4 → E4 → Quaternion ℝ) (w : ℕ → E4 → Quaternion ℝ),
      let V := U \ Z
      let μ := (volume : Measure E4).restrict V
      μ = volume.restrict U →
      (∀ n i, MemLp (r' n i) 2 μ) → (∀ n, MemLp (w n) 2 μ) →
      (∀ n (φ : E4 → Quaternion ℝ),
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
          (∫ x, ⟪w n x, D (Aq n) i φ x⟫_ℝ ∂μ) = 0) ∧
        (∫ x, ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
          ⟪r' n i x, D (Aq n) j φ x⟫_ℝ ∂μ) = 0) →
      let R := fun (i : Fin 4) (n : ℕ) (x : E4) => r' n i x * (Y n x)⁻¹
      let E₀ := fun n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict U)).toReal
      ∀ M : ℝ, 0 ≤ M → (∀ n, E₀ n ≤ M) →
      ∀ t : ℕ → ℝ,
      ((∀ n, t n = 1) ∨ (Tendsto E₀ atTop (𝓝 0) ∧
        Tendsto (fun n => |t n| * E₀ n) atTop (𝓝 0))) →
      ∃ (σ : ℕ → ℕ) (δ : ℝ) (T' : Fin 4 → ℕ → E4 → Quaternion ℝ)
        (F : ℕ → E4 → Quaternion ℝ),
        StrictMono σ ∧ 0 < δ ∧ Metric.ball (0 : E4) δ ⊆ U ∧
        (∀ i, StrongReadAt 3 0 (T' i) ∧
          StrongReadAt 3 0 (fun n z => t (σ n) • T' i n z)) ∧
        (∀ i n, Continuous (T' i n) ∧
          T' i n =ᵐ[volume.restrict (Metric.ball (0 : E4) δ)] R i (σ n)) ∧
        (∀ n, F n =ᵐ[volume.restrict (Metric.ball (0 : E4) δ)]
            (fun z => w (σ n) z * (Y (σ n) z)⁻¹) ∧
          ContDiffOn ℝ 1 (F n) (Metric.ball 0 δ) ∧
          ∀ i z, z ∈ Metric.ball 0 δ →
            d i (F n) z = T' i n z - B i z * F n z + F n z * C i (σ n) z) ∧
        ∀ b : ℕ → E4 → Quaternion ℝ,
          (∀ n, (∀ᵐ z ∂μ, ‖b n z‖ = 1) ∧ MemLp (w n - b n) 2 μ) →
          Tendsto (fun n => (eLpNorm (w n - b n) 2 μ).toReal) atTop (𝓝 0) →
          ∃ r K : ℝ,
          0 < r ∧ 0 ≤ K ∧ Metric.closedBall (0 : E4) r ⊆ Metric.ball 0 δ ∧
          (∀ n z, z ∈ Metric.closedBall 0 r →
            ‖fderiv ℝ (F n) z‖ ≤ K ∧ ∀ i, ‖t (σ n) • T' i n z‖ ≤ K) ∧
          (∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall 0 r,
            |‖F n z‖ - 1| < 1 / 4 ∧ 1 / 2 ≤ ‖F n z‖ ∧ ‖F n z‖ ≤ 2) := by
  intro split normal Z U T hU h0 hUT hTB R₀ hR₀ hbox ε hε H ρ B hH hpos hρ hρpos
    hB hBre hH₀ hρ₀ d D hflat C basis coord Aq Y hC hcont hY ha r' w V μ hμ hr hw
    htest R E₀ M hM hbound t ht
  have hUB : U ⊆ Ball := hUT.trans hTB
  have hVT : V ⊆ T := fun _ hz => hUT hz.1
  have hBU : ∀ i, ContDiffOn ℝ ∞ (B i) U := fun i => (hB i).mono hUT
  have hrU : ∀ n i, MemLp (r' n i) 2 (volume.restrict U) := by
    rw [← hμ]
    exact hr
  -- Choose the weak derivative once per sample, before restricting either
  -- the tests or the curvature equations.
  let a := fun n => Classical.choose (ha n)
  have ha' : ∀ n,
      let J := fun z i j =>
        a n i j z - a n j i z + Aq n i z * Aq n j z - Aq n j z * Aq n i z
      (∀ O : Set E4, IsOpen O → O ⊆ T →
        ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
          weakSixLocalDirection O (Aq n j) (a n i j) i) ∧
      (∀ᵐ z ∂(volume.restrict T), ∀ p : Fin 6,
        J z (pairFirst p) (pairSecond p) +
          ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q •
            J z (pairFirst q) (pairSecond q)) = 0) :=
    fun n => Classical.choose_spec (ha n)
  have hlocal : ∀ n (O : Set E4), IsOpen O → IsCompact (closure O) →
      closure O ⊆ V → ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
        weakSixLocalDirection O (Aq n j) (a n i j) i := by
    intro n O hO _hc hOV
    exact (ha' n).1 O hO (subset_closure.trans (hOV.trans hVT))
  have hrows : ∀ n, ∀ᵐ z ∂μ, ∀ k : Fin 3,
      let J := fun i j =>
        a n i j z - a n j i z + Aq n i z * Aq n j z - Aq n j z * Aq n i z
      J (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
        ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) (firstPairs k) q •
          J (pairFirst q) (pairSecond q)) = 0 := by
    intro n
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVT (ha' n).2] with z hz
    exact fun k => hz (firstPairs k)
  have hYU : ∀ n, ContDiffOn ℝ 1 (Y n) U ∧ ∀ z ∈ U, ‖Y n z‖ = 1 :=
    fun n => ⟨(hY n).1.mono hUT, fun z hz => ((hY n).2 z (hUT hz)).1⟩
  obtain ⟨σ, δ, T', F, hσ, hδ, hδU, hread, hT', hF⟩ :=
    one_physical_gauge_reads_both_scales_on_the_very_same_window
      split U 0 hU h0 hUB R₀ hR₀ hbox ε hε H ρ B
      (hH.mono hUT) (fun z hz => hpos z (hUT hz)) (hρ.mono hUT) hBU hH₀ hρ₀
      (fun z hz => hflat z (hUT hz)) C basis coord hC r' Y Aq a w
      (fun n => ⟨(hYU n).1, (hYU n).2, hrU n, hlocal n, hrows n,
        fun i => (hcont n i).1.mono hVT, hw n, htest n,
        fun i z hz => ((hY n).2 z (hVT hz)).2 i⟩)
      (fun z hz => hρpos z (hUT hz)) (fun n i => (hcont n i).2.1.mono hUT)
      (fun n i z hz => ⟨hBre i z (hUT hz), (hcont n i).2.2 z (hUT hz)⟩)
      M hM hbound t ht
  refine ⟨σ, δ, T', F, hσ, hδ, hδU, hread, hT', hF, ?_⟩
  intro b hb hl
  exact recoverBounds U hU h0 hUB μ hμ σ hσ δ hδ hδU B C T' F Y w b t
    hBU hC hread hYU hw hF hb hl

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let normal := fun x : E4 => (WithLp.ofLp (split x)).2
    let Z := {x : E4 | normal x = 0}
    ∀ (U T : Set E4), IsOpen U → (0 : E4) ∈ U → U ⊆ T → T ⊆ Ball →
    ∀ R₀ : ℝ, 0 < R₀ →
    Metric.closedBall (0 : E4) R₀ ⊆
      {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    ∀ ε : ℝ, |ε| = 1 →
    ∀ (H : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
      ContDiffOn ℝ ∞ H T → (∀ x ∈ T, (H x).PosDef) →
      ContDiffOn ℝ ∞ ρ T → (∀ x ∈ T, 0 < ρ x) →
      (∀ i, ContDiffOn ℝ ∞ (B i) T) → (∀ i z, z ∈ T → (B i z).re = 0) →
      H 0 = 1 → ρ 0 = 1 →
      let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ) (x : E4) =>
        fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
      let D := fun (A : Fin 4 → E4 → Quaternion ℝ)
        (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
          d i v x + B i x * v x - v x * A i x
      (∀ x ∈ T, ∀ i j,
        d i (B j) x - d j (B i) x + B i x * B j x - B j x * B i x = 0) →
      ∀ (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
        (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
        (_coord : (Fin 2 × Fin 2) ≃ Fin 4)
        (Aq : ℕ → Fin 4 → E4 → Quaternion ℝ) (Y : ℕ → E4 → Quaternion ℝ),
      (∀ j, StrongReadAt 3 0 (C j)) →
      (∀ n j, ContinuousOn (Aq n j) T ∧ ContinuousOn (C j n) T ∧
        ∀ z ∈ T, (C j n z).re = 0) →
      (∀ n, ContDiffOn ℝ 1 (Y n) T ∧ ∀ z ∈ T,
        ‖Y n z‖ = 1 ∧ ∀ j, d j (Y n) z + C j n z * Y n z = Y n z * Aq n j z) →
      (∀ n, ∃ a : Fin 4 → Fin 4 → E4 → Quaternion ℝ,
        let R := fun z i j =>
          a i j z - a j i z + Aq n i z * Aq n j z - Aq n j z * Aq n i z
        (∀ O : Set E4, IsOpen O → O ⊆ T →
          ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
            weakSixLocalDirection O (Aq n j) (a i j) i) ∧
        (∀ᵐ z ∂(volume.restrict T), ∀ p : Fin 6,
          R z (pairFirst p) (pairSecond p) +
            ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q •
              R z (pairFirst q) (pairSecond q)) = 0)) →
      ∀ (r' : ℕ → Fin 4 → E4 → Quaternion ℝ) (w : ℕ → E4 → Quaternion ℝ),
      let V := U \ Z
      let μ := (volume : Measure E4).restrict V
      μ = volume.restrict U →
      (∀ n i, MemLp (r' n i) 2 μ) → (∀ n, MemLp (w n) 2 μ) →
      (∀ n (φ : E4 → Quaternion ℝ),
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
          (∫ x, ⟪w n x, D (Aq n) i φ x⟫_ℝ ∂μ) = 0) ∧
        (∫ x, ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
          ⟪r' n i x, D (Aq n) j φ x⟫_ℝ ∂μ) = 0) →
      let R := fun (i : Fin 4) (n : ℕ) (x : E4) => r' n i x * (Y n x)⁻¹
      let E₀ := fun n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict U)).toReal
      ∀ M : ℝ, 0 ≤ M → (∀ n, E₀ n ≤ M) →
      ∀ t : ℕ → ℝ,
      ((∀ n, t n = 1) ∨ (Tendsto E₀ atTop (𝓝 0) ∧
        Tendsto (fun n => |t n| * E₀ n) atTop (𝓝 0))) →
      ∃ (σ : ℕ → ℕ) (δ : ℝ) (T' : Fin 4 → ℕ → E4 → Quaternion ℝ)
        (F : ℕ → E4 → Quaternion ℝ),
        StrictMono σ ∧ 0 < δ ∧ Metric.ball (0 : E4) δ ⊆ U ∧
        (∀ i, StrongReadAt 3 0 (T' i) ∧
          StrongReadAt 3 0 (fun n z => t (σ n) • T' i n z)) ∧
        (∀ i n, Continuous (T' i n) ∧
          T' i n =ᵐ[volume.restrict (Metric.ball (0 : E4) δ)] R i (σ n)) ∧
        (∀ n, F n =ᵐ[volume.restrict (Metric.ball (0 : E4) δ)]
            (fun z => w (σ n) z * (Y (σ n) z)⁻¹) ∧
          ContDiffOn ℝ 1 (F n) (Metric.ball 0 δ) ∧
          ∀ i z, z ∈ Metric.ball 0 δ →
            d i (F n) z = T' i n z - B i z * F n z + F n z * C i (σ n) z) ∧
        ∀ b : ℕ → E4 → Quaternion ℝ,
          (∀ n, (∀ᵐ z ∂μ, ‖b n z‖ = 1) ∧ MemLp (w n - b n) 2 μ) →
          Tendsto (fun n => (eLpNorm (w n - b n) 2 μ).toReal) atTop (𝓝 0) →
          ∃ r K : ℝ,
          0 < r ∧ 0 ≤ K ∧ Metric.closedBall (0 : E4) r ⊆ Metric.ball 0 δ ∧
          (∀ n z, z ∈ Metric.closedBall 0 r →
            ‖fderiv ℝ (F n) z‖ ≤ K ∧ ∀ i, ‖t (σ n) • T' i n z‖ ≤ K) ∧
          (∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall 0 r,
            |‖F n z‖ - 1| < 1 / 4 ∧ 1 / 2 ≤ ‖F n z‖ ∧ ‖F n z‖ ≤ 2) := both_physical_tests_give_the_same_strong_word_and_one_lower_bound

end KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalTestsGiveTheSameStrongWordAndOneLowerBound
