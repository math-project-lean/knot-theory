import KnotHolonomy.ProofExecution20261113.OriginalTheSameGaugeIsReadBackAtEveryMovingPointNearTheAxis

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
open OriginalTheSameGaugeIsReadBackAtEveryMovingPointNearTheAxis
local notation "Quat" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoWeakTestsGivePointwiseBoundsOnEveryOneOfTheChosenLifts

private theorem restore_window
    {U W : Set E4} {μ : Measure E4}
    (hμ : μ = volume.restrict U) (hWU : W ⊆ U)
    {w v : E4 → Quat} (hw : ∀ᵐ z ∂(μ.restrict W), w z = v z) :
    w =ᵐ[volume.restrict W] v := by
  rw [hμ, Measure.restrict_restrict_of_subset hWU] at hw
  exact hw

private theorem read_intersection
    {W D T : Set E4} (hW : IsOpen W) (hD : IsOpen D) (hDT : D ⊆ T)
    {raw g w F Y : E4 → Quat} {χ : E4 → E4} {A : E4 → Quat ≃ₗᵢ[ℝ] Quat}
    (hg : ∀ O : Set E4, IsOpen O →
      (∀ z ∈ O, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
      (∀ u : Quat, ContinuousOn (fun z => A z u) O) →
      ContinuousOn F O → ContinuousOn Y O →
      (∀ z ∈ O, ‖Y z‖ = 1) →
      (∀ᵐ z ∂volume.restrict O, F z = A z (raw (χ z)) * (Y z)⁻¹) →
      ContinuousOn (g ∘ χ) O ∧ ContinuousOn g (χ '' O) ∧
      (g =ᵐ[volume.restrict (χ '' O)] raw) ∧
      ∀ z ∈ O,
        A z (g (χ z)) = F z * Y z ∧ ‖g (χ z)‖ = ‖F z‖ ∧
        (F z ≠ 0 → (‖F z‖⁻¹ • F z) * Y z = ‖A z (g (χ z))‖⁻¹ • A z (g (χ z))))
    (hχ : ∀ z ∈ W, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible)
    (hA : ∀ u : Quat, ContinuousOn (fun z => A z u) W)
    (hF : ContinuousOn F D) (hY : ContinuousOn Y T) (hunit : ∀ z ∈ T, ‖Y z‖ = 1)
    (hw : w =ᵐ[volume.restrict W] (fun z => A z (raw (χ z))))
    (he : F =ᵐ[volume.restrict D] (fun z => w z * (Y z)⁻¹)) :
    ContinuousOn (g ∘ χ) (W ∩ D) ∧ ContinuousOn g (χ '' (W ∩ D)) ∧
    (g =ᵐ[volume.restrict (χ '' (W ∩ D))] raw) ∧
    ∀ z ∈ W ∩ D,
      A z (g (χ z)) = F z * Y z ∧ ‖g (χ z)‖ = ‖F z‖ ∧
      (F z ≠ 0 → (‖F z‖⁻¹ • F z) * Y z = ‖A z (g (χ z))‖⁻¹ • A z (g (χ z))) := by
  have hleft : W ∩ D ⊆ W := inter_subset_left
  have hright : W ∩ D ⊆ D := inter_subset_right
  have hT := hright.trans hDT
  refine hg (W ∩ D) (hW.inter hD) (fun z hz => hχ z hz.1)
    (fun u => (hA u).mono hleft) (hF.mono hright) (hY.mono hT)
    (fun z hz => hunit z (hT hz)) ?_
  have hw' : ∀ᵐ z ∂volume.restrict (W ∩ D), w z = A z (raw (χ z)) :=
    ae_mono (Measure.restrict_mono hleft le_rfl) hw
  have he' : ∀ᵐ z ∂volume.restrict (W ∩ D), F z = w z * (Y z)⁻¹ :=
    ae_mono (Measure.restrict_mono hright le_rfl) he
  filter_upwards [hw', he'] with z hwz hez
  rw [hez, hwz]

theorem the_two_weak_tests_give_pointwise_bounds_on_every_one_of_the_chosen_lifts :
  ∀ raw g : (ℕ × ℕ) → E4 → Quat,
    (∀ n (U : Set E4) (χ : E4 → E4) (A : E4 → Quat ≃ₗᵢ[ℝ] Quat)
        (F Y : E4 → Quat), IsOpen U →
        (∀ z ∈ U, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
        (∀ u : Quat, ContinuousOn (fun z => A z u) U) →
        ContinuousOn F U → ContinuousOn Y U →
        (∀ z ∈ U, ‖Y z‖ = 1) →
        (∀ᵐ z ∂volume.restrict U,
          F z = A z (raw n (χ z)) * (Y z)⁻¹) →
        ContinuousOn (g n ∘ χ) U ∧
        ContinuousOn (g n) (χ '' U) ∧
        (g n =ᵐ[volume.restrict (χ '' U)] raw n) ∧
        ∀ z ∈ U,
          A z (g n (χ z)) = F z * Y z ∧
          ‖g n (χ z)‖ = ‖F z‖ ∧
          (F z ≠ 0 →
            (‖F z‖⁻¹ • F z) * Y z =
              ‖A z (g n (χ z))‖⁻¹ • A z (g n (χ z)))) →
    ∀ idx : ℕ → ℕ × ℕ,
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
      ∀ (W : ℕ → Set E4) (χ : ℕ → E4 → E4) (𝒯 : ℕ → E4 → Quat ≃ₗᵢ[ℝ] Quat),
        (∀ n, IsOpen (W n) ∧ W n ⊆ U ∧
          (∀ z ∈ W n, ContDiffAt ℝ 1 (χ n) z ∧ (fderiv ℝ (χ n) z).IsInvertible) ∧
          (∀ u : Quat, ContinuousOn (fun z => 𝒯 n z u) (W n)) ∧
          (∀ᵐ z ∂(μ.restrict (W n)), w n z = 𝒯 n z (raw (idx n) (χ n z)))) →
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
          (∀ z : ℕ → E4, Tendsto z atTop (𝓝 0) →
            ∀ᶠ n in atTop, z n ∈ Metric.closedBall 0 r ∧
              |‖F n (z n)‖ - 1| < 1 / 4 ∧
              1 / 2 ≤ ‖F n (z n)‖ ∧ ‖F n (z n)‖ ≤ 2 ∧
              ‖fderiv ℝ (F n) (z n)‖ ≤ K ∧ ∀ i, ‖t (σ n) • T' i n (z n)‖ ≤ K) ∧
          (∀ n,
            let O := W (σ n) ∩ Metric.ball 0 δ
            let G := g (idx (σ n))
            ContinuousOn (G ∘ χ (σ n)) O ∧ ContinuousOn G (χ (σ n) '' O) ∧
            (G =ᵐ[volume.restrict (χ (σ n) '' O)] raw (idx (σ n))) ∧
            ∀ z ∈ O,
              let v := G (χ (σ n) z)
              let a := 𝒯 (σ n) z v
              a = F n z * Y (σ n) z ∧ ‖v‖ = ‖F n z‖ ∧
              (F n z ≠ 0 →
                (‖F n z‖⁻¹ • F n z) * Y (σ n) z = ‖a‖⁻¹ • a)) ∧
          (∀ᶠ n in atTop, ∀ z ∈ W (σ n) ∩ Metric.closedBall 0 r,
            let v := g (idx (σ n)) (χ (σ n) z)
            1 / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 ∧
            ‖fderiv ℝ (F n) z‖ ≤ K ∧ ∀ i, ‖t (σ n) • T' i n z‖ ≤ K) ∧
          ∀ z : ℕ → E4, Tendsto z atTop (𝓝 0) →
            (∀ᶠ n in atTop, z n ∈ W n) →
            ∀ᶠ n in atTop,
              let p := z (σ n)
              let v := g (idx (σ n)) (χ (σ n) p)
              let a := 𝒯 (σ n) p v
              p ∈ W (σ n) ∩ Metric.closedBall 0 r ∧
              a = F n p * Y (σ n) p ∧ ‖v‖ = ‖F n p‖ ∧
              (F n p ≠ 0 → (‖F n p‖⁻¹ • F n p) * Y (σ n) p = ‖a‖⁻¹ • a) ∧
              1 / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 ∧
              ‖fderiv ℝ (F n) p‖ ≤ K ∧ ∀ i, ‖t (σ n) • T' i n p‖ ≤ K := by
  intro raw g hg idx split normal Z U T hU h0 hUT hTB R₀ hR₀ hbox ε hε H ρ B
    hH hpos hρ hρpos hB hBre hH₀ hρ₀ d D hflat C basis coord Aq Y hC hcont hY ha
    r' w V μ hμ hr hw htest R E₀ M hM hbound t ht b w₀ b₀ hb hw₀ hb₀ hl W χ 𝒯 hW
  obtain ⟨σ, δ, T', F, r, K, hσ, hδ, hδU, hread, hT', hF, hrpos, hK, hsub,
      hder, hunit, hae, hmove⟩ :=
    the_same_gauge_is_read_back_at_every_moving_point_near_the_axis
      split U T hU h0 hUT hTB R₀ hR₀ hbox ε hε H ρ B hH hpos hρ hρpos
      hB hBre hH₀ hρ₀ hflat C basis coord Aq Y hC hcont hY ha r' w hμ hr hw
      htest M hM hbound t ht b w₀ b₀ hb hw₀ hb₀ hl
  let O := fun n => W (σ n) ∩ Metric.ball (0 : E4) δ
  let G := fun n => g (idx (σ n))
  let v := fun n z => G n (χ (σ n) z)
  let a := fun n z => 𝒯 (σ n) z (v n z)
  have hlift : ∀ n,
      ContinuousOn (G n ∘ χ (σ n)) (O n) ∧
      ContinuousOn (G n) (χ (σ n) '' O n) ∧
      (G n =ᵐ[volume.restrict (χ (σ n) '' O n)] raw (idx (σ n))) ∧
      ∀ z ∈ O n,
        a n z = F n z * Y (σ n) z ∧ ‖v n z‖ = ‖F n z‖ ∧
        (F n z ≠ 0 →
          (‖F n z‖⁻¹ • F n z) * Y (σ n) z = ‖a n z‖⁻¹ • a n z) := by
    intro n
    obtain ⟨ho, hu, hc, ht', he⟩ := hW (σ n)
    have he' : w (σ n) =ᵐ[volume.restrict (W (σ n))]
        (fun z => 𝒯 (σ n) z (raw (idx (σ n)) (χ (σ n) z))) :=
      restore_window (w := w (σ n))
        (v := fun z => 𝒯 (σ n) z (raw (idx (σ n)) (χ (σ n) z))) hμ hu he
    exact read_intersection (raw := raw (idx (σ n))) (g := G n)
      (w := w (σ n)) (F := F n) (Y := Y (σ n)) (χ := χ (σ n)) (A := 𝒯 (σ n))
      ho Metric.isOpen_ball (hδU.trans hUT)
      (fun S => hg (idx (σ n)) S (χ (σ n)) (𝒯 (σ n)) (F n) (Y (σ n)))
      hc ht' (hF n).2.1.continuousOn (hY (σ n)).1.continuousOn
      (fun z hz => ((hY (σ n)).2 z hz).1) he' (hF n).1
  have hins : ∀ n, W (σ n) ∩ Metric.closedBall (0 : E4) r ⊆ O n :=
    fun _ _ hz => ⟨hz.1, hsub hz.2⟩
  have hbounds : ∀ᶠ n in atTop, ∀ z ∈ W (σ n) ∩ Metric.closedBall 0 r,
      1 / 2 ≤ ‖v n z‖ ∧ ‖v n z‖ ≤ 2 ∧
      ‖fderiv ℝ (F n) z‖ ≤ K ∧ ∀ i, ‖t (σ n) • T' i n z‖ ≤ K := by
    filter_upwards [hunit] with n hn
    intro z hz
    have he := ((hlift n).2.2.2 z (hins n hz)).2.1
    obtain ⟨_, hlo, hhi⟩ := hn z hz.2
    rw [he]
    exact ⟨hlo, hhi, hder n z hz.2⟩
  refine ⟨σ, δ, T', F, r, K, hσ, hδ, hδU, hread, hT', hF, hrpos, hK, hsub,
    hder, hunit, hae, hmove, hlift, hbounds, ?_⟩
  intro z hz hzW
  have hzσ : Tendsto (fun n => z (σ n)) atTop (𝓝 0) := hz.comp hσ.tendsto_atTop
  have hzWσ : ∀ᶠ n in atTop, z (σ n) ∈ W (σ n) := hσ.tendsto_atTop.eventually hzW
  filter_upwards [hmove _ hzσ, hzWσ, hbounds] with n hn hw' hbn
  have hin : z (σ n) ∈ W (σ n) ∩ Metric.closedBall 0 r := ⟨hw', hn.1⟩
  obtain ⟨he, hnorm, hscale⟩ := (hlift n).2.2.2 _ (hins n hin)
  exact ⟨hin, he, hnorm, hscale, hbn _ hin⟩

private theorem checkedExpected :
  ∀ raw g : (ℕ × ℕ) → E4 → Quat,
    (∀ n (U : Set E4) (χ : E4 → E4) (A : E4 → Quat ≃ₗᵢ[ℝ] Quat)
        (F Y : E4 → Quat), IsOpen U →
        (∀ z ∈ U, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
        (∀ u : Quat, ContinuousOn (fun z => A z u) U) →
        ContinuousOn F U → ContinuousOn Y U →
        (∀ z ∈ U, ‖Y z‖ = 1) →
        (∀ᵐ z ∂volume.restrict U,
          F z = A z (raw n (χ z)) * (Y z)⁻¹) →
        ContinuousOn (g n ∘ χ) U ∧
        ContinuousOn (g n) (χ '' U) ∧
        (g n =ᵐ[volume.restrict (χ '' U)] raw n) ∧
        ∀ z ∈ U,
          A z (g n (χ z)) = F z * Y z ∧
          ‖g n (χ z)‖ = ‖F z‖ ∧
          (F z ≠ 0 →
            (‖F z‖⁻¹ • F z) * Y z =
              ‖A z (g n (χ z))‖⁻¹ • A z (g n (χ z)))) →
    ∀ idx : ℕ → ℕ × ℕ,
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
      ∀ (W : ℕ → Set E4) (χ : ℕ → E4 → E4) (𝒯 : ℕ → E4 → Quat ≃ₗᵢ[ℝ] Quat),
        (∀ n, IsOpen (W n) ∧ W n ⊆ U ∧
          (∀ z ∈ W n, ContDiffAt ℝ 1 (χ n) z ∧ (fderiv ℝ (χ n) z).IsInvertible) ∧
          (∀ u : Quat, ContinuousOn (fun z => 𝒯 n z u) (W n)) ∧
          (∀ᵐ z ∂(μ.restrict (W n)), w n z = 𝒯 n z (raw (idx n) (χ n z)))) →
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
          (∀ z : ℕ → E4, Tendsto z atTop (𝓝 0) →
            ∀ᶠ n in atTop, z n ∈ Metric.closedBall 0 r ∧
              |‖F n (z n)‖ - 1| < 1 / 4 ∧
              1 / 2 ≤ ‖F n (z n)‖ ∧ ‖F n (z n)‖ ≤ 2 ∧
              ‖fderiv ℝ (F n) (z n)‖ ≤ K ∧ ∀ i, ‖t (σ n) • T' i n (z n)‖ ≤ K) ∧
          (∀ n,
            let O := W (σ n) ∩ Metric.ball 0 δ
            let G := g (idx (σ n))
            ContinuousOn (G ∘ χ (σ n)) O ∧ ContinuousOn G (χ (σ n) '' O) ∧
            (G =ᵐ[volume.restrict (χ (σ n) '' O)] raw (idx (σ n))) ∧
            ∀ z ∈ O,
              let v := G (χ (σ n) z)
              let a := 𝒯 (σ n) z v
              a = F n z * Y (σ n) z ∧ ‖v‖ = ‖F n z‖ ∧
              (F n z ≠ 0 →
                (‖F n z‖⁻¹ • F n z) * Y (σ n) z = ‖a‖⁻¹ • a)) ∧
          (∀ᶠ n in atTop, ∀ z ∈ W (σ n) ∩ Metric.closedBall 0 r,
            let v := g (idx (σ n)) (χ (σ n) z)
            1 / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 ∧
            ‖fderiv ℝ (F n) z‖ ≤ K ∧ ∀ i, ‖t (σ n) • T' i n z‖ ≤ K) ∧
          ∀ z : ℕ → E4, Tendsto z atTop (𝓝 0) →
            (∀ᶠ n in atTop, z n ∈ W n) →
            ∀ᶠ n in atTop,
              let p := z (σ n)
              let v := g (idx (σ n)) (χ (σ n) p)
              let a := 𝒯 (σ n) p v
              p ∈ W (σ n) ∩ Metric.closedBall 0 r ∧
              a = F n p * Y (σ n) p ∧ ‖v‖ = ‖F n p‖ ∧
              (F n p ≠ 0 → (‖F n p‖⁻¹ • F n p) * Y (σ n) p = ‖a‖⁻¹ • a) ∧
              1 / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 ∧
              ‖fderiv ℝ (F n) p‖ ≤ K ∧ ∀ i, ‖t (σ n) • T' i n p‖ ≤ K := the_two_weak_tests_give_pointwise_bounds_on_every_one_of_the_chosen_lifts

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoWeakTestsGivePointwiseBoundsOnEveryOneOfTheChosenLifts
