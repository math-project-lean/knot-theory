import KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalTestsGiveTheSameStrongWordAndOneLowerBound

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
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts (StrongReadAt)
open OriginalBothPhysicalTestsGiveTheSameStrongWordAndOneLowerBound

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameGaugeIsReadBackAtEveryMovingPointNearTheAxis

theorem the_same_gauge_is_read_back_at_every_moving_point_near_the_axis :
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
      ∀ (b : ℕ → E4 → Quaternion ℝ) (w₀ b₀ : ℕ → Lp (Quaternion ℝ) 2 μ),
        (∀ n, ∀ᵐ z ∂μ, ‖b n z‖ = 1) →
        (∀ n, ⇑(w₀ n) =ᵐ[μ] w n) → (∀ n, ⇑(b₀ n) =ᵐ[μ] b n) →
        Tendsto (fun n => ‖w₀ n - b₀ n‖) atTop (𝓝 0) →
      ∃ (σ : ℕ → ℕ) (δ : ℝ) (T' : Fin 4 → ℕ → E4 → Quaternion ℝ)
        (F : ℕ → E4 → Quaternion ℝ) (r K : ℝ),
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
          0 < r ∧ 0 ≤ K ∧ Metric.closedBall (0 : E4) r ⊆ Metric.ball 0 δ ∧
          (∀ n z, z ∈ Metric.closedBall 0 r →
            ‖fderiv ℝ (F n) z‖ ≤ K ∧ ∀ i, ‖t (σ n) • T' i n z‖ ≤ K) ∧
          (∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall 0 r,
            |‖F n z‖ - 1| < 1 / 4 ∧ 1 / 2 ≤ ‖F n z‖ ∧ ‖F n z‖ ≤ 2) ∧
          (∀ n, ∀ᵐ z ∂(volume.restrict (Metric.ball (0 : E4) δ)),
            F n z * Y (σ n) z = w (σ n) z) ∧
          ∀ z : ℕ → E4, Tendsto z atTop (𝓝 0) →
            ∀ᶠ n in atTop, z n ∈ Metric.closedBall 0 r ∧
              |‖F n (z n)‖ - 1| < 1 / 4 ∧
              1 / 2 ≤ ‖F n (z n)‖ ∧ ‖F n (z n)‖ ≤ 2 ∧
              ‖fderiv ℝ (F n) (z n)‖ ≤ K ∧ ∀ i, ‖t (σ n) • T' i n (z n)‖ ≤ K := by
  intro split normal Z U T hU h0 hUT hTB R₀ hR₀ hbox ε hε H ρ B hH hpos hρ hρpos
    hB hBre hH₀ hρ₀ d D hflat C basis coord Aq Y hC hcont hY ha r' w V μ hμ hr hw
    htest R E₀ M hM hbound t ht b w₀ b₀ hb hw₀ hb₀ hl
  have hdiff : ∀ n, ⇑(w₀ n - b₀ n) =ᵐ[μ] w n - b n := by
    intro n
    filter_upwards [Lp.coeFn_sub (w₀ n) (b₀ n), hw₀ n, hb₀ n] with z hs hu hv
    exact hs.trans (congrArg₂ (fun x y : Quaternion ℝ => x - y) hu hv)
  have hmem : ∀ n, MemLp (w n - b n) 2 μ :=
    fun n => (memLp_congr_ae (hdiff n)).mp (Lp.memLp (w₀ n - b₀ n))
  have hlim : Tendsto (fun n => (eLpNorm (w n - b n) 2 μ).toReal) atTop (𝓝 0) := by
    refine hl.congr' (Eventually.of_forall fun n => ?_)
    rw [Lp.norm_def, eLpNorm_congr_ae (hdiff n)]
  obtain ⟨σ, δ, T', F, hσ, hδ, hδU, hread, hT', hF, hcomp⟩ :=
    both_physical_tests_give_the_same_strong_word_and_one_lower_bound
      split U T hU h0 hUT hTB R₀ hR₀ hbox ε hε H ρ B hH hpos hρ hρpos
      hB hBre hH₀ hρ₀ hflat C basis coord Aq Y hC hcont hY ha r' w hμ hr hw
      htest M hM hbound t ht
  obtain ⟨r, K, hrpos, hK, hsub, hder, hunit⟩ :=
    hcomp b (fun n => ⟨hb n, hmem n⟩) hlim
  refine ⟨σ, δ, T', F, r, K, hσ, hδ, hδU, hread, hT', hF,
    hrpos, hK, hsub, hder, hunit, ?_, ?_⟩
  · intro n
    filter_upwards [(hF n).1, ae_restrict_mem Metric.isOpen_ball.measurableSet] with z he hz
    have hy := ((hY (σ n)).2 z (hUT (hδU hz))).1
    have hne : Y (σ n) z ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
    change F n z = w (σ n) z * (Y (σ n) z)⁻¹ at he
    rw [he, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  · intro z hz
    have hin : ∀ᶠ n in atTop, z n ∈ Metric.closedBall 0 r :=
      hz (Metric.closedBall_mem_nhds (0 : E4) hrpos)
    filter_upwards [hin, hunit] with n hn hu
    obtain ⟨hnear, hlo, hhi⟩ := hu (z n) hn
    exact ⟨hn, hnear, hlo, hhi, hder n (z n) hn⟩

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
      ∀ (b : ℕ → E4 → Quaternion ℝ) (w₀ b₀ : ℕ → Lp (Quaternion ℝ) 2 μ),
        (∀ n, ∀ᵐ z ∂μ, ‖b n z‖ = 1) →
        (∀ n, ⇑(w₀ n) =ᵐ[μ] w n) → (∀ n, ⇑(b₀ n) =ᵐ[μ] b n) →
        Tendsto (fun n => ‖w₀ n - b₀ n‖) atTop (𝓝 0) →
      ∃ (σ : ℕ → ℕ) (δ : ℝ) (T' : Fin 4 → ℕ → E4 → Quaternion ℝ)
        (F : ℕ → E4 → Quaternion ℝ) (r K : ℝ),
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
          0 < r ∧ 0 ≤ K ∧ Metric.closedBall (0 : E4) r ⊆ Metric.ball 0 δ ∧
          (∀ n z, z ∈ Metric.closedBall 0 r →
            ‖fderiv ℝ (F n) z‖ ≤ K ∧ ∀ i, ‖t (σ n) • T' i n z‖ ≤ K) ∧
          (∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall 0 r,
            |‖F n z‖ - 1| < 1 / 4 ∧ 1 / 2 ≤ ‖F n z‖ ∧ ‖F n z‖ ≤ 2) ∧
          (∀ n, ∀ᵐ z ∂(volume.restrict (Metric.ball (0 : E4) δ)),
            F n z * Y (σ n) z = w (σ n) z) ∧
          ∀ z : ℕ → E4, Tendsto z atTop (𝓝 0) →
            ∀ᶠ n in atTop, z n ∈ Metric.closedBall 0 r ∧
              |‖F n (z n)‖ - 1| < 1 / 4 ∧
              1 / 2 ≤ ‖F n (z n)‖ ∧ ‖F n (z n)‖ ≤ 2 ∧
              ‖fderiv ℝ (F n) (z n)‖ ≤ K ∧ ∀ i, ‖t (σ n) • T' i n (z n)‖ ≤ K := the_same_gauge_is_read_back_at_every_moving_point_near_the_axis

end KnotHolonomy.ProofExecution20261113.OriginalTheSameGaugeIsReadBackAtEveryMovingPointNearTheAxis
