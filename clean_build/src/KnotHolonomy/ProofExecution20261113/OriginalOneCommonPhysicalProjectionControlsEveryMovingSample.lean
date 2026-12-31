import KnotHolonomy.ProofExecution20261113.OriginalAConvergentLiftOfAnyFailingSequenceAlreadyGivesTheWholeLowerBound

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
open scoped ENNReal
open OriginalAConvergentLiftOfAnyFailingSequenceAlreadyGivesTheWholeLowerBound
local notation "Quat" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCommonPhysicalProjectionControlsEveryMovingSample

/-- The same energy sequence controls the distance to the unit field and
the total cost of all four derivative rows. -/
private theorem boundsFromBudget
    (c : ℝ≥0∞) (E : ℕ → ℝ) (hE : Tendsto E atTop (𝓝 0))
    (μ : Measure E4) (U : Set E4)
    (w b : ℕ → Lp Quat 2 μ) (R : ℕ → Fin 4 → Lp Quat 2 μ)
    (hw : ∀ n, ‖w n - b n‖ ^ 2 ≤ c.toReal * (125 * E n))
    (hr : ∀ n, (∑ i, (eLpNorm (⇑(R n i)) 2 (volume.restrict U)).toReal) ≤
      16 * 2 * c.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * E n)) :
    Tendsto (fun n => ‖w n - b n‖) atTop (𝓝 0) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n,
      (∑ i, (eLpNorm (⇑(R n i)) 2 (volume.restrict U)).toReal) ≤ M := by
  have hsqrt : Tendsto (fun n => Real.sqrt (c.toReal * (125 * E n))) atTop (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero] using
      ((hE.const_mul 125).const_mul c.toReal).sqrt
  constructor
  · refine squeeze_zero (fun n => norm_nonneg (w n - b n)) (fun n => ?_) hsqrt
    exact (Real.sqrt_sq (norm_nonneg (w n - b n))).symm.le.trans
      (Real.sqrt_le_sqrt (hw n))
  · let cost := fun n => ∑ i, (eLpNorm (⇑(R n i)) 2 (volume.restrict U)).toReal
    have hmajor : Tendsto
        (fun n => 16 * 2 * c.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * E n))
        atTop (𝓝 0) := by
      simpa only [mul_zero, Real.sqrt_zero] using
        ((hE.const_mul 25).sqrt.const_mul ((16 : ℝ) * 2 * c.toReal ^ (1 / 2 : ℝ)))
    have hpos : ∀ n, 0 ≤ cost n :=
      fun _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hcost : Tendsto cost atTop (𝓝 0) := squeeze_zero hpos hr hmajor
    obtain ⟨M, hM⟩ := hcost.bddAbove_range
    have hb : ∀ n, cost n ≤ M := fun n => hM ⟨n, rfl⟩
    exact ⟨M, (hpos 0).trans (hb 0), hb⟩

/-- Restriction to the open chart preserves the original measure, so
the chosen field can be used without changing its representative. -/
private theorem readOnWindow
    (V W : Set E4) (hW : IsOpen W) (hVW : V ⊆ W)
    (P : Type) (enc : P → E4) (v : P → Quat) (raw : E4 → Quat)
    (hv : ∀ p, raw (enc p) = v p)
    (π₁ : E4 → P) (frame : E4 → Quat ≃ₗᵢ[ℝ] Quat)
    (w : E4 → Quat)
    (hw : w =ᵐ[volume.restrict V] fun z => frame z (v (π₁ z))) :
    ∀ᵐ z ∂((volume.restrict V).restrict W),
      w z = frame z (raw ((enc ∘ π₁) z)) := by
  rw [Measure.restrict_restrict hW.measurableSet, Set.inter_eq_self_of_subset_right hVW]
  filter_upwards [hw] with z hz
  exact hz.trans (congrArg (frame z) (hv (π₁ z)).symm)

theorem one_common_physical_projection_controls_every_moving_sample :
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
    ∀ (P : Type) (enc : P → E4) (v : (ℕ × ℕ) → P → Quat),
    (∀ i p, raw i (enc p) = v i p) →
    ∀ (X : Type) (L : ℕ → ℕ) (idx : ℕ → ℕ × ℕ) (π₀ : ℕ → ℕ → X → P),
    let good := fun n j x =>
      1 / 2 ≤ ‖g (idx n) (enc (π₀ n j x))‖ ∧ ‖g (idx n) (enc (π₀ n j x))‖ ≤ 2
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
          let V := U \ Z
          let μ := (volume : Measure E4).restrict V
          μ = volume.restrict U ∧
          ∃ (W : Set E4) (π₁ : ℕ → E4 → P) (frame : E4 → Quat ≃ₗᵢ[ℝ] Quat),
            IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
            (∀ n, ∀ z ∈ W, ContDiffAt ℝ 1 (enc ∘ π₁ n) z ∧
              (fderiv ℝ (enc ∘ π₁ n) z).IsInvertible) ∧
            (∀ u : Quat, ContinuousOn (fun z => frame z u) W) ∧
            (∃ z : ℕ → E4, Tendsto z atTop (𝓝 0) ∧
              ∀ᶠ n in atTop, z n ∈ W ∧
                π₀ (s (s' n)) (j (s' n)) (x (s' n)) = π₁ n (z n)) ∧
            ∃ (c : ℝ≥0∞) (E : ℕ → ℝ), Tendsto E atTop (𝓝 0) ∧
            ∀ n, ∃ W₁ b' : Lp Quat 2 μ, ∃ R : Fin 4 → Lp Quat 2 μ,
              (⇑W₁ =ᵐ[μ] fun z => frame z (v (idx (s (s' n))) (π₁ n z))) ∧
              (∀ᵐ z ∂μ, ‖b' z‖ = 1) ∧
              ‖W₁ - b'‖ ^ 2 ≤ c.toReal * (125 * E n) ∧
              (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) ≤
                16 * 2 * c.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * E n) ∧
              ∀ φ : E4 → Quat, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
              (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂μ) +
                (∫ x, ⟪W₁ x, D (Aq n) i φ x⟫_ℝ ∂μ) = 0) ∧
              (∫ x, ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
                ⟪R i x, D (Aq n) j φ x⟫_ℝ ∂μ) = 0) →
    ∀ᶠ n in atTop, ∀ j < L n, ∀ x, good n j x := by
  intro raw g hg P enc v hv X L idx π₀ good hlift
  refine a_convergent_lift_of_any_failing_sequence_already_gives_the_whole_lower_bound
    raw g hg X L idx (fun n j x => enc (π₀ n j x)) ?_
  intro s hs j hj x hx
  obtain ⟨s', hs', split, U, T, hU, h0, hUT, hTB, R₀, hR₀, hbox, ε, hε, H, ρ, B,
      hH, hpos, hρ, hρpos, hB, hBre, hH₀, hρ₀, hflat, C, basis, coord, Aq, Y,
      hC, hcont, hY, ha, hμ, W, π₁, frame, hW, hVW, hWU, hχ, hframe,
      ⟨z, hz, hzW⟩, c, E, hE, hdata⟩ := hlift s hs j hj x hx
  choose w b R hfields using hdata
  obtain ⟨hdist, M, hM, hbound⟩ :=
    boundsFromBudget c E hE _ U w b R
      (fun n => (hfields n).2.2.1) (fun n => (hfields n).2.2.2.1)
  refine ⟨s', hs', split, U, T, hU, h0, hUT, hTB, R₀, hR₀, hbox, ε, hε, H, ρ, B,
    hH, hpos, hρ, hρpos, hB, hBre, hH₀, hρ₀, hflat, C, basis, coord, Aq, Y,
    hC, hcont, hY, ha, (fun n i => ⇑(R n i)), (fun n => ⇑(w n)), hμ,
    (fun n i => Lp.memLp (R n i)), (fun n => Lp.memLp (w n)),
    (fun n => (hfields n).2.2.2.2), M, hM, hbound, (fun n => ⇑(b n)), w, b,
    (fun n => (hfields n).2.1), (fun _ => Filter.EventuallyEq.rfl),
    (fun _ => Filter.EventuallyEq.rfl), hdist,
    (fun _ => W), (fun n => enc ∘ π₁ n), (fun _ => frame), ?_, z, hz, ?_⟩
  · intro n
    exact ⟨hW, hWU, hχ n, hframe,
      readOnWindow _ W hW hVW P enc (v (idx (s (s' n)))) (raw (idx (s (s' n))))
        (hv _) (π₁ n) frame (w n) (hfields n).1⟩
  · exact hzW.mono fun _ hn => ⟨hn.1, congrArg enc hn.2⟩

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
    ∀ (P : Type) (enc : P → E4) (v : (ℕ × ℕ) → P → Quat),
    (∀ i p, raw i (enc p) = v i p) →
    ∀ (X : Type) (L : ℕ → ℕ) (idx : ℕ → ℕ × ℕ) (π₀ : ℕ → ℕ → X → P),
    let good := fun n j x =>
      1 / 2 ≤ ‖g (idx n) (enc (π₀ n j x))‖ ∧ ‖g (idx n) (enc (π₀ n j x))‖ ≤ 2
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
          let V := U \ Z
          let μ := (volume : Measure E4).restrict V
          μ = volume.restrict U ∧
          ∃ (W : Set E4) (π₁ : ℕ → E4 → P) (frame : E4 → Quat ≃ₗᵢ[ℝ] Quat),
            IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
            (∀ n, ∀ z ∈ W, ContDiffAt ℝ 1 (enc ∘ π₁ n) z ∧
              (fderiv ℝ (enc ∘ π₁ n) z).IsInvertible) ∧
            (∀ u : Quat, ContinuousOn (fun z => frame z u) W) ∧
            (∃ z : ℕ → E4, Tendsto z atTop (𝓝 0) ∧
              ∀ᶠ n in atTop, z n ∈ W ∧
                π₀ (s (s' n)) (j (s' n)) (x (s' n)) = π₁ n (z n)) ∧
            ∃ (c : ℝ≥0∞) (E : ℕ → ℝ), Tendsto E atTop (𝓝 0) ∧
            ∀ n, ∃ W₁ b' : Lp Quat 2 μ, ∃ R : Fin 4 → Lp Quat 2 μ,
              (⇑W₁ =ᵐ[μ] fun z => frame z (v (idx (s (s' n))) (π₁ n z))) ∧
              (∀ᵐ z ∂μ, ‖b' z‖ = 1) ∧
              ‖W₁ - b'‖ ^ 2 ≤ c.toReal * (125 * E n) ∧
              (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) ≤
                16 * 2 * c.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * E n) ∧
              ∀ φ : E4 → Quat, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
              (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂μ) +
                (∫ x, ⟪W₁ x, D (Aq n) i φ x⟫_ℝ ∂μ) = 0) ∧
              (∫ x, ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
                ⟪R i x, D (Aq n) j φ x⟫_ℝ ∂μ) = 0) →
    ∀ᶠ n in atTop, ∀ j < L n, ∀ x, good n j x := one_common_physical_projection_controls_every_moving_sample

end KnotHolonomy.ProofExecution20261113.OriginalOneCommonPhysicalProjectionControlsEveryMovingSample
