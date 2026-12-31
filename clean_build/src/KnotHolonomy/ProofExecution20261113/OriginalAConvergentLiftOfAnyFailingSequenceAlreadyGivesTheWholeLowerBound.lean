import KnotHolonomy.ProofExecution20261113.OriginalTheTwoWeakTestsGivePointwiseBoundsOnEveryOneOfTheChosenLifts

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
open OriginalTheTwoWeakTestsGivePointwiseBoundsOnEveryOneOfTheChosenLifts
local notation "Quat" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalAConvergentLiftOfAnyFailingSequenceAlreadyGivesTheWholeLowerBound

theorem a_convergent_lift_of_any_failing_sequence_already_gives_the_whole_lower_bound :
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
    ∀ (X : Type) (L : ℕ → ℕ) (idx : ℕ → ℕ × ℕ) (π₀ : ℕ → ℕ → X → E4),
    let good := fun n j x =>
      1 / 2 ≤ ‖g (idx n) (π₀ n j x)‖ ∧ ‖g (idx n) (π₀ n j x)‖ ≤ 2
    (∀ s : ℕ → ℕ, StrictMono s →
      ∀ j : ℕ → ℕ, (∀ n, j n < L (s n)) →
      ∀ x : ℕ → X, (∀ n, ¬ good (s n) (j n) (x n)) →
      ∃ s' : ℕ → ℕ, StrictMono s' ∧
      ∃ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
        let normal := fun x : E4 => (WithLp.ofLp (split x)).2
        let Z := {x : E4 | normal x = 0}
        ∃ (U T : Set E4), IsOpen U ∧ (0 : E4) ∈ U ∧ U ⊆ T ∧ T ⊆ Ball ∧
        ∃ R₀ : ℝ, 0 < R₀ ∧
        Metric.closedBall (0 : E4) R₀ ⊆
          {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
        ∃ ε : ℝ, |ε| = 1 ∧
        ∃ (H : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
          ContDiffOn ℝ ∞ H T ∧ (∀ x ∈ T, (H x).PosDef) ∧
          ContDiffOn ℝ ∞ ρ T ∧ (∀ x ∈ T, 0 < ρ x) ∧
          (∀ i, ContDiffOn ℝ ∞ (B i) T) ∧ (∀ i z, z ∈ T → (B i z).re = 0) ∧
          H 0 = 1 ∧ ρ 0 = 1 ∧
          let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ) (x : E4) =>
            fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
          let D := fun (A : Fin 4 → E4 → Quaternion ℝ)
            (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
              d i v x + B i x * v x - v x * A i x
          (∀ x ∈ T, ∀ i j,
            d i (B j) x - d j (B i) x + B i x * B j x - B j x * B i x = 0) ∧
          ∃ (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
            (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
            (_coord : (Fin 2 × Fin 2) ≃ Fin 4)
            (Aq : ℕ → Fin 4 → E4 → Quaternion ℝ) (Y : ℕ → E4 → Quaternion ℝ),
          (∀ j, StrongReadAt 3 0 (C j)) ∧
          (∀ n j, ContinuousOn (Aq n j) T ∧ ContinuousOn (C j n) T ∧
            ∀ z ∈ T, (C j n z).re = 0) ∧
          (∀ n, ContDiffOn ℝ 1 (Y n) T ∧ ∀ z ∈ T,
            ‖Y n z‖ = 1 ∧ ∀ j, d j (Y n) z + C j n z * Y n z = Y n z * Aq n j z) ∧
          (∀ n, ∃ a : Fin 4 → Fin 4 → E4 → Quaternion ℝ,
            let R := fun z i j =>
              a i j z - a j i z + Aq n i z * Aq n j z - Aq n j z * Aq n i z
            (∀ O : Set E4, IsOpen O → O ⊆ T →
              ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
                weakSixLocalDirection O (Aq n j) (a i j) i) ∧
            (∀ᵐ z ∂(volume.restrict T), ∀ p : Fin 6,
              R z (pairFirst p) (pairSecond p) +
                ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q •
                  R z (pairFirst q) (pairSecond q)) = 0)) ∧
          ∃ (r' : ℕ → Fin 4 → E4 → Quaternion ℝ) (w : ℕ → E4 → Quaternion ℝ),
          let V := U \ Z
          let μ := (volume : Measure E4).restrict V
          μ = volume.restrict U ∧
          (∀ n i, MemLp (r' n i) 2 μ) ∧ (∀ n, MemLp (w n) 2 μ) ∧
          (∀ n (φ : E4 → Quaternion ℝ),
            ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
            (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
              (∫ x, ⟪w n x, D (Aq n) i φ x⟫_ℝ ∂μ) = 0) ∧
            (∫ x, ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
              ⟪r' n i x, D (Aq n) j φ x⟫_ℝ ∂μ) = 0) ∧
          let E₀ := fun n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict U)).toReal
          ∃ M : ℝ, 0 ≤ M ∧ (∀ n, E₀ n ≤ M) ∧
          ∃ (b : ℕ → E4 → Quaternion ℝ) (w₀ b₀ : ℕ → Lp (Quaternion ℝ) 2 μ),
            (∀ n, ∀ᵐ z ∂μ, ‖b n z‖ = 1) ∧
            (∀ n, ⇑(w₀ n) =ᵐ[μ] w n) ∧ (∀ n, ⇑(b₀ n) =ᵐ[μ] b n) ∧
            Tendsto (fun n => ‖w₀ n - b₀ n‖) atTop (𝓝 0) ∧
          ∃ (W : ℕ → Set E4) (χ : ℕ → E4 → E4) (𝒯 : ℕ → E4 → Quat ≃ₗᵢ[ℝ] Quat),
            (∀ n, IsOpen (W n) ∧ W n ⊆ U ∧
              (∀ z ∈ W n, ContDiffAt ℝ 1 (χ n) z ∧ (fderiv ℝ (χ n) z).IsInvertible) ∧
              (∀ u : Quat, ContinuousOn (fun z => 𝒯 n z u) (W n)) ∧
              (∀ᵐ z ∂(μ.restrict (W n)), w n z = 𝒯 n z (raw (idx (s (s' n))) (χ n z)))) ∧
          ∃ z : ℕ → E4, Tendsto z atTop (𝓝 0) ∧
            ∀ᶠ n in atTop, z n ∈ W n ∧
              π₀ (s (s' n)) (j (s' n)) (x (s' n)) = χ n (z n)) →
    ∀ᶠ n in atTop, ∀ j < L n, ∀ x, good n j x := by
  intro raw g hg X L idx π₀ good hlift
  by_contra h
  have hbad : ∃ᶠ n in atTop, ¬ (∀ j < L n, ∀ x, good n j x) :=
    not_eventually.mp h
  obtain ⟨s, hs, hfail⟩ := extraction_of_frequently_atTop hbad
  have hchoose : ∀ n, ∃ j, j < L (s n) ∧ ∃ x, ¬ good (s n) j x := by
    intro n
    obtain ⟨j, hj⟩ := not_forall.mp (hfail n)
    obtain ⟨hlt, hx⟩ := not_imp.mp hj
    exact ⟨j, hlt, not_forall.mp hx⟩
  choose j hjx using hchoose
  have hj : ∀ n, j n < L (s n) := fun n => (hjx n).1
  choose x hbadx using fun n => (hjx n).2
  obtain ⟨s', _hs', split, U, T, hU, h0, hUT, hTB, R₀, hR₀, hbox, ε, hε, H, ρ, B,
      hH, hpos, hρ, hρpos, hB, hBre, hH₀, hρ₀, hflat, C, basis, coord, Aq, Y,
      hC, hcont, hY, ha, r', w, hμ, hr, hw, htest, M, hM, hbound, b, w₀, b₀,
      hb, hw₀, hb₀, hl, W, χ, 𝒯, hW, z, hz, hzW⟩ :=
    hlift s hs j hj x hbadx
  obtain ⟨σ, _δ, _T', _F, _r, _K, hσ, _hδ, _hδU, _hread, _hT', _hF, _hrpos,
      _hK, _hsub, _hder, _hunit, _hae, _hmove, _hwindow, _hbounds, hmoving⟩ :=
    the_two_weak_tests_give_pointwise_bounds_on_every_one_of_the_chosen_lifts
      raw g hg (fun n => idx (s (s' n))) split U T hU h0 hUT hTB R₀ hR₀ hbox
      ε hε H ρ B hH hpos hρ hρpos hB hBre hH₀ hρ₀ hflat C basis coord Aq Y
      hC hcont hY ha r' w hμ hr hw htest M hM hbound (fun _ => 1)
      (Or.inl fun _ => rfl) b w₀ b₀ hb hw₀ hb₀ hl W χ 𝒯 hW
  have hmem : ∀ᶠ n in atTop, z n ∈ W n := hzW.mono fun _ hn => hn.1
  obtain ⟨n, hn, he⟩ :=
    ((hmoving z hz hmem).and (hσ.tendsto_atTop.eventually hzW)).exists
  apply hbadx (s' (σ n))
  unfold good
  rw [he.2]
  exact ⟨hn.2.2.2.2.1, hn.2.2.2.2.2.1⟩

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
    ∀ (X : Type) (L : ℕ → ℕ) (idx : ℕ → ℕ × ℕ) (π₀ : ℕ → ℕ → X → E4),
    let good := fun n j x =>
      1 / 2 ≤ ‖g (idx n) (π₀ n j x)‖ ∧ ‖g (idx n) (π₀ n j x)‖ ≤ 2
    (∀ s : ℕ → ℕ, StrictMono s →
      ∀ j : ℕ → ℕ, (∀ n, j n < L (s n)) →
      ∀ x : ℕ → X, (∀ n, ¬ good (s n) (j n) (x n)) →
      ∃ s' : ℕ → ℕ, StrictMono s' ∧
      ∃ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
        let normal := fun x : E4 => (WithLp.ofLp (split x)).2
        let Z := {x : E4 | normal x = 0}
        ∃ (U T : Set E4), IsOpen U ∧ (0 : E4) ∈ U ∧ U ⊆ T ∧ T ⊆ Ball ∧
        ∃ R₀ : ℝ, 0 < R₀ ∧
        Metric.closedBall (0 : E4) R₀ ⊆
          {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
        ∃ ε : ℝ, |ε| = 1 ∧
        ∃ (H : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
          ContDiffOn ℝ ∞ H T ∧ (∀ x ∈ T, (H x).PosDef) ∧
          ContDiffOn ℝ ∞ ρ T ∧ (∀ x ∈ T, 0 < ρ x) ∧
          (∀ i, ContDiffOn ℝ ∞ (B i) T) ∧ (∀ i z, z ∈ T → (B i z).re = 0) ∧
          H 0 = 1 ∧ ρ 0 = 1 ∧
          let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ) (x : E4) =>
            fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
          let D := fun (A : Fin 4 → E4 → Quaternion ℝ)
            (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
              d i v x + B i x * v x - v x * A i x
          (∀ x ∈ T, ∀ i j,
            d i (B j) x - d j (B i) x + B i x * B j x - B j x * B i x = 0) ∧
          ∃ (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
            (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
            (_coord : (Fin 2 × Fin 2) ≃ Fin 4)
            (Aq : ℕ → Fin 4 → E4 → Quaternion ℝ) (Y : ℕ → E4 → Quaternion ℝ),
          (∀ j, StrongReadAt 3 0 (C j)) ∧
          (∀ n j, ContinuousOn (Aq n j) T ∧ ContinuousOn (C j n) T ∧
            ∀ z ∈ T, (C j n z).re = 0) ∧
          (∀ n, ContDiffOn ℝ 1 (Y n) T ∧ ∀ z ∈ T,
            ‖Y n z‖ = 1 ∧ ∀ j, d j (Y n) z + C j n z * Y n z = Y n z * Aq n j z) ∧
          (∀ n, ∃ a : Fin 4 → Fin 4 → E4 → Quaternion ℝ,
            let R := fun z i j =>
              a i j z - a j i z + Aq n i z * Aq n j z - Aq n j z * Aq n i z
            (∀ O : Set E4, IsOpen O → O ⊆ T →
              ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
                weakSixLocalDirection O (Aq n j) (a i j) i) ∧
            (∀ᵐ z ∂(volume.restrict T), ∀ p : Fin 6,
              R z (pairFirst p) (pairSecond p) +
                ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q •
                  R z (pairFirst q) (pairSecond q)) = 0)) ∧
          ∃ (r' : ℕ → Fin 4 → E4 → Quaternion ℝ) (w : ℕ → E4 → Quaternion ℝ),
          let V := U \ Z
          let μ := (volume : Measure E4).restrict V
          μ = volume.restrict U ∧
          (∀ n i, MemLp (r' n i) 2 μ) ∧ (∀ n, MemLp (w n) 2 μ) ∧
          (∀ n (φ : E4 → Quaternion ℝ),
            ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
            (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
              (∫ x, ⟪w n x, D (Aq n) i φ x⟫_ℝ ∂μ) = 0) ∧
            (∫ x, ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
              ⟪r' n i x, D (Aq n) j φ x⟫_ℝ ∂μ) = 0) ∧
          let E₀ := fun n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict U)).toReal
          ∃ M : ℝ, 0 ≤ M ∧ (∀ n, E₀ n ≤ M) ∧
          ∃ (b : ℕ → E4 → Quaternion ℝ) (w₀ b₀ : ℕ → Lp (Quaternion ℝ) 2 μ),
            (∀ n, ∀ᵐ z ∂μ, ‖b n z‖ = 1) ∧
            (∀ n, ⇑(w₀ n) =ᵐ[μ] w n) ∧ (∀ n, ⇑(b₀ n) =ᵐ[μ] b n) ∧
            Tendsto (fun n => ‖w₀ n - b₀ n‖) atTop (𝓝 0) ∧
          ∃ (W : ℕ → Set E4) (χ : ℕ → E4 → E4) (𝒯 : ℕ → E4 → Quat ≃ₗᵢ[ℝ] Quat),
            (∀ n, IsOpen (W n) ∧ W n ⊆ U ∧
              (∀ z ∈ W n, ContDiffAt ℝ 1 (χ n) z ∧ (fderiv ℝ (χ n) z).IsInvertible) ∧
              (∀ u : Quat, ContinuousOn (fun z => 𝒯 n z u) (W n)) ∧
              (∀ᵐ z ∂(μ.restrict (W n)), w n z = 𝒯 n z (raw (idx (s (s' n))) (χ n z)))) ∧
          ∃ z : ℕ → E4, Tendsto z atTop (𝓝 0) ∧
            ∀ᶠ n in atTop, z n ∈ W n ∧
              π₀ (s (s' n)) (j (s' n)) (x (s' n)) = χ n (z n)) →
    ∀ᶠ n in atTop, ∀ j < L n, ∀ x, good n j x := a_convergent_lift_of_any_failing_sequence_already_gives_the_whole_lower_bound

end KnotHolonomy.ProofExecution20261113.OriginalAConvergentLiftOfAnyFailingSequenceAlreadyGivesTheWholeLowerBound
