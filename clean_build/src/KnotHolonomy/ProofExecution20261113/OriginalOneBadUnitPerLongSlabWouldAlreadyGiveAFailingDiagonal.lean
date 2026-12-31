import KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalEndUsesOneRepresentativeBeforeAnyProbeIsChosen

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
open OriginalEveryPhysicalEndUsesOneRepresentativeBeforeAnyProbeIsChosen
local notation "Quat" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalOneBadUnitPerLongSlabWouldAlreadyGiveAFailingDiagonal

/-- One failed reading on each of arbitrarily late slabs would give a failing
sequence even when each test window has only one index. -/
theorem one_bad_unit_per_long_slab_would_already_give_a_failing_diagonal :
  ∀ (P : Type) (enc : P → E4) (v : (ℕ × ℕ) → P → Quat),
    Function.Injective enc →
    ∃ raw g : (ℕ × ℕ) → E4 → Quat,
      (∀ i p, raw i (enc p) = v i p) ∧
      (∀ n : ℕ × ℕ,
        (∀ U : Set E4, IsOpen U → ∀ f : E4 → Quat, ContinuousOn f U →
          (f =ᵐ[volume.restrict U] raw n) → EqOn (g n) f U) ∧
        ∀ (U : Set E4) (χ : E4 → E4) (A : E4 → Quat ≃ₗᵢ[ℝ] Quat)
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
                ‖A z (g n (χ z))‖⁻¹ • A z (g n (χ z)))) ∧
    ∀ (X : Type) (N : ℕ → ℕ) (read : ℕ → X → P),
    let good := fun (a n j : ℕ) (x : X) =>
      1 / 2 ≤ ‖g (a, n) (enc (read j x))‖ ∧ ‖g (a, n) (enc (read j x))‖ ≤ 2
    (∀ a n j : ℕ → ℕ, Tendsto a atTop atTop →
      (∀ k, 3 ≤ a k ∧ a k ≤ n k ∧ a k + 1 ≤ j k ∧ j k + 4 ≤ N (n k)) →
      ∀ x : ℕ → X, (∀ k, ¬ good (a k) (n k) (j k) (x k)) →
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
                read (j (s' n)) (x (s' n)) = π₁ n (z n)) ∧
            ∃ (c : ℝ≥0∞) (E : ℕ → ℝ), Tendsto E atTop (𝓝 0) ∧
            ∀ k, ∃ W₁ b' : Lp Quat 2 μ, ∃ R : Fin 4 → Lp Quat 2 μ,
              (⇑W₁ =ᵐ[μ] fun z => frame z (v (a (s' k), n (s' k)) (π₁ k z))) ∧
              (∀ᵐ z ∂μ, ‖b' z‖ = 1) ∧
              ‖W₁ - b'‖ ^ 2 ≤ c.toReal * (125 * E k) ∧
              (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) ≤
                16 * 2 * c.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * E k) ∧
              ∀ φ : E4 → Quat, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
              (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂μ) +
                (∫ x, ⟪W₁ x, D (Aq k) i φ x⟫_ℝ ∂μ) = 0) ∧
              (∫ x, ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
                ⟪R i x, D (Aq k) j φ x⟫_ℝ ∂μ) = 0) →
    ∀ᶠ a : ℕ in atTop, ∀ n ≥ a, ∀ j : ℕ, a + 1 ≤ j → j + 4 ≤ N n →
      ∀ x : X, good a n j x := by
  intro P enc v hinj
  obtain ⟨raw, g, hraw, hg, hprobe⟩ :=
    every_physical_end_uses_one_representative_before_any_probe_is_chosen P enc v hinj
  refine ⟨raw, g, hraw, hg, ?_⟩
  intro X N read good hgeom
  by_contra hfail
  have hbad : ∀ k : ℕ, ∃ a n j : ℕ, ∃ x : X,
      k ≤ a ∧ (3 ≤ a ∧ a ≤ n ∧ a + 1 ≤ j ∧ j + 4 ≤ N n) ∧ ¬ good a n j x := by
    intro k
    by_contra hnone
    apply hfail
    refine (eventually_ge_atTop (max k 3)).mono ?_
    intro a ha n hn j hj hj' x
    by_contra hx
    exact hnone ⟨a, n, j, x, (le_max_left _ _).trans ha,
      ⟨(le_max_right _ _).trans ha, hn, hj, hj'⟩, hx⟩
  choose a n j x hx using hbad
  have ha : Tendsto a atTop atTop :=
    tendsto_atTop_mono (f := id) (fun k => (hx k).1) tendsto_id
  have htest := hprobe X (fun _ => 1) (fun k => (a k, n k)) (fun k _ => read (j k))
  have hevent : ∀ᶠ k in atTop, ∀ l : ℕ, l < 1 → ∀ y : X, good (a k) (n k) (j k) y := by
    apply htest
    intro s hs _l _hl y hy
    obtain ⟨s', hs', split, U, T, hU, hzero, hUT, hT, R₀, hR, hbox, ε, hε,
      H, ρ, B, hH, hpos, hρ, hρpos, hB, him, hH₀, hρ₀, hflat, C, Aq, Y, hrest⟩ :=
      hgeom (a ∘ s) (n ∘ s) (j ∘ s) (ha.comp hs.tendsto_atTop)
        (fun k => (hx (s k)).2.1) y hy
    have hrank : Module.finrank ℝ (Quaternion ℝ) = 4 :=
      Quaternion.finrank_eq_four (R := ℝ)
    let b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ) :=
      (stdOrthonormalBasis ℝ (Quaternion ℝ)).reindex (finCongr hrank)
    exact ⟨s', hs', split, U, T, hU, hzero, hUT, hT, R₀, hR, hbox, ε, hε,
      H, ρ, B, hH, hpos, hρ, hρpos, hB, him, hH₀, hρ₀, hflat, C, b,
      finProdFinEquiv, Aq, Y, hrest⟩
  obtain ⟨k, hk⟩ := hevent.exists
  exact (hx k).2.2 (hk 0 Nat.zero_lt_one (x k))

private theorem checkedExpected :
  ∀ (P : Type) (enc : P → E4) (v : (ℕ × ℕ) → P → Quat),
    Function.Injective enc →
    ∃ raw g : (ℕ × ℕ) → E4 → Quat,
      (∀ i p, raw i (enc p) = v i p) ∧
      (∀ n : ℕ × ℕ,
        (∀ U : Set E4, IsOpen U → ∀ f : E4 → Quat, ContinuousOn f U →
          (f =ᵐ[volume.restrict U] raw n) → EqOn (g n) f U) ∧
        ∀ (U : Set E4) (χ : E4 → E4) (A : E4 → Quat ≃ₗᵢ[ℝ] Quat)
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
                ‖A z (g n (χ z))‖⁻¹ • A z (g n (χ z)))) ∧
    ∀ (X : Type) (N : ℕ → ℕ) (read : ℕ → X → P),
    let good := fun (a n j : ℕ) (x : X) =>
      1 / 2 ≤ ‖g (a, n) (enc (read j x))‖ ∧ ‖g (a, n) (enc (read j x))‖ ≤ 2
    (∀ a n j : ℕ → ℕ, Tendsto a atTop atTop →
      (∀ k, 3 ≤ a k ∧ a k ≤ n k ∧ a k + 1 ≤ j k ∧ j k + 4 ≤ N (n k)) →
      ∀ x : ℕ → X, (∀ k, ¬ good (a k) (n k) (j k) (x k)) →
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
                read (j (s' n)) (x (s' n)) = π₁ n (z n)) ∧
            ∃ (c : ℝ≥0∞) (E : ℕ → ℝ), Tendsto E atTop (𝓝 0) ∧
            ∀ k, ∃ W₁ b' : Lp Quat 2 μ, ∃ R : Fin 4 → Lp Quat 2 μ,
              (⇑W₁ =ᵐ[μ] fun z => frame z (v (a (s' k), n (s' k)) (π₁ k z))) ∧
              (∀ᵐ z ∂μ, ‖b' z‖ = 1) ∧
              ‖W₁ - b'‖ ^ 2 ≤ c.toReal * (125 * E k) ∧
              (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) ≤
                16 * 2 * c.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * E k) ∧
              ∀ φ : E4 → Quat, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
              (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂μ) +
                (∫ x, ⟪W₁ x, D (Aq k) i φ x⟫_ℝ ∂μ) = 0) ∧
              (∫ x, ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
                ⟪R i x, D (Aq k) j φ x⟫_ℝ ∂μ) = 0) →
    ∀ᶠ a : ℕ in atTop, ∀ n ≥ a, ∀ j : ℕ, a + 1 ≤ j → j + 4 ≤ N n →
      ∀ x : X, good a n j x := one_bad_unit_per_long_slab_would_already_give_a_failing_diagonal

end KnotHolonomy.ProofExecution20261113.OriginalOneBadUnitPerLongSlabWouldAlreadyGiveAFailingDiagonal
