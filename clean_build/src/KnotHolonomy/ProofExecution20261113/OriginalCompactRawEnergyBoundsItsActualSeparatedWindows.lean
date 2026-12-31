import KnotHolonomy.ProofExecution20261113.OriginalSeparatedRawWindowsUseTheirActualCommonSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau

noncomputable section

open Set Filter MeasureTheory
open scoped Classical _root_.Topology ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactRawEnergyBoundsItsActualSeparatedWindows

universe u

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open private protectedObservedWindow from
  KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalPuncturedMassWholeType

set_option linter.unusedVariables false in
def ExpectedWholeB2699 : Prop :=
  ∀ (J : Type u) [DecidableEq J] [Countable J]
    (ν : ℕ) (E : ℝ) (K₀ O U : Set E4) (θ : E4 → ℝ) (g₀ : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (weakJ : ℕ → Fin 4 → Fin 4 → E4 → V)
    (fEnergy : J → E4 → ℝ) (axis : J → Bool) (sourceIndex : ℕ → ℕ)
    (center : J → ℕ → E4) (radius : J → ℕ → ℝ),
    let raw := fun n => nativeObservedEnergyDensity g₀ (A n) (weakJ n)
    let e := fun n => nativeCutoffEnergyDensity K₀ θ g₀ (A n) (weakJ n)
    let rawOnK := fun n => K₀.indicator (raw n)
    let μ := fun n => (volume : Measure E4).withDensity (ENNReal.ofReal ∘ raw n)
    let μK := fun n => (volume : Measure E4).withDensity (ENNReal.ofReal ∘ rawOnK n)
    let μcut := fun n => (volume : Measure E4).withDensity (ENNReal.ofReal ∘ e n)
    let energy := fun i => ∫ x, fEnergy i x ∂(volume : Measure E4)
    let ψ := fun i n (x : E4) => center i n + radius i n • x
    let q := fun i n x => (radius i n)^4 * e (sourceIndex n) (ψ i n x)
    0 < ν → 0 ≤ E → IsCompact K₀ → U ⊆ O → O ⊆ K₀ →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    (∀ i j : Fin 4, ContinuousOn (fun x => g₀ x i j) K₀) →
    (∀ x ∈ K₀, (g₀ x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (weakJ n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    (∀ n, (∫ x in K₀, raw n x ∂(volume : Measure E4)) ≤ E) →
    (∀ i, (if axis i then 4 * Real.pi ^ 2 / (ν : ℝ) else 4 * Real.pi ^ 2) ≤ energy i) →
    (∀ i n, 0 < radius i n) →
    (∀ i j, i ≠ j → Tendsto (fun n =>
      radius i n / radius j n + radius j n / radius i n +
        dist (center i n) (center j n) / radius i n) atTop atTop) →
    (∀ i, protectedObservedWindow U raw e (q i) (fEnergy i) sourceIndex (ψ i)) →
    let relativeCenter := fun i j n =>
      (radius i n + radius j n)⁻¹ • (center j n - center i n)
    let scalePart := fun i j n => radius j n / (radius i n + radius j n)
    let compactCenter := fun i j n =>
      (1 + ‖relativeCenter i j n‖)⁻¹ • relativeCenter i j n
    (∀ n, Integrable (rawOnK n) (volume : Measure E4) ∧
      μK n Set.univ ≤ ENNReal.ofReal E ∧
      ∀ Q : Set E4, MeasurableSet Q → Q ⊆ U →
        μK n Q = μ n Q ∧
        (∫ x in Q, rawOnK n x) = ∫ x in Q, raw n x) ∧
    ∃ (subseq : ℕ → ℕ) (collision : J → J → Option E4)
      (scaleLimit : J → J → ℝ) (centerLimit : J → J → E4),
      let c := fun i n => center i (subseq n)
      let r := fun i n => radius i (subseq n)
      let normalizedCenter := fun i j n => (r i n)⁻¹ • (c j n - c i n)
      let ratio := fun i j n => r j n / r i n
      let sourceIndex' := sourceIndex ∘ subseq
      let q' := fun i n => q i (subseq n)
      let ψ' := fun i n => ψ i (subseq n)
      StrictMono subseq ∧
      (∀ i j,
        scaleLimit i j ∈ Icc 0 1 ∧ centerLimit i j ∈ Metric.closedBall (0 : E4) 1 ∧
        Tendsto (scalePart i j ∘ subseq) atTop (𝓝 (scaleLimit i j)) ∧
        Tendsto (compactCenter i j ∘ subseq) atTop (𝓝 (centerLimit i j))) ∧
      (∀ i j, i ≠ j →
        Tendsto (fun n => dist (c i n) (c j n) / (r i n + r j n)) atTop atTop ∨
        (∃ p, collision i j = some p ∧ Tendsto (normalizedCenter i j) atTop (𝓝 p) ∧
          Tendsto (ratio i j) atTop (𝓝 0)) ∨
        (∃ p, collision j i = some p ∧ Tendsto (normalizedCenter j i) atTop (𝓝 p) ∧
          Tendsto (ratio j i) atTop (𝓝 0))) ∧
      (∀ i, protectedObservedWindow U raw e (q' i) (fEnergy i) sourceIndex' (ψ' i)) ∧
      ∃ R : J → ℝ,
        (∀ i, 1 < R i) ∧
        (∀ i n, Integrable (q' i n) (volume : Measure E4) ∧ (∀ x, 0 ≤ q' i n x) ∧
          ∀ Q : Set E4, MeasurableSet Q →
            (∫ x in Q, q' i n x) = ∫ x in ψ' i n '' Q, e (sourceIndex' n) x) ∧
        (∀ I : Finset J, ∃ δ : J → ℝ,
          let P := fun i => I.image (fun j => (collision i j).getD 0)
          let W := fun i => Metric.closedBall (0 : E4) (R i) \
            ⋃ p ∈ P i, Metric.ball p (δ i)
          (∀ i ∈ I, 0 < δ i ∧ IsCompact (W i) ∧ MeasurableSet (W i) ∧
            energy i / 2 < ∫ x in W i, fEnergy i x) ∧
          ∀ᶠ n in atTop,
            (∀ i ∈ I,
              let K := ψ' i n '' W i
              MeasurableSet K ∧ K ⊆ U ∧
              μ (sourceIndex' n) K = μcut (sourceIndex' n) K ∧
              (∫ x in K, raw (sourceIndex' n) x) = (∫ x in K, e (sourceIndex' n) x) ∧
              energy i / 2 ≤ (∫ x in W i, q' i n x) ∧
              ENNReal.ofReal (energy i / 2) ≤ μ (sourceIndex' n) K) ∧
            (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (ψ' i n '' W i) (ψ' j n '' W j))) ∧
        Finite J ∧ (Nat.card J : ℝ) ≤ 2 * E / (4 * Real.pi ^ 2 / (ν : ℝ)) ∧
        ∀ I : Finset J, ∃ (n : ℕ) (K : J → Set E4),
          (∀ i ∈ I, MeasurableSet (K i) ∧ K i ⊆ U ∧
            μ n (K i) = μcut n (K i) ∧
            ENNReal.ofReal (energy i / 2) ≤ μ n (K i)) ∧
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j)) ∧
          (∑ i ∈ I, energy i / 2) ≤ E


private theorem energy_agrees_on_measurable_subset {U Q : Set E4} {f g : E4 → ℝ}
    (hfg : EqOn f g U) (hQ : MeasurableSet Q) (hQU : Q ⊆ U) :
    (volume : Measure E4).withDensity (ENNReal.ofReal ∘ f) Q =
      (volume : Measure E4).withDensity (ENNReal.ofReal ∘ g) Q ∧
      (∫ x in Q, f x) = ∫ x in Q, g x := by
  have hAE : f =ᵐ[(volume : Measure E4).restrict Q] g :=
    (ae_restrict_mem (μ := (volume : Measure E4)) hQ).mono (fun _ hx => hfg (hQU hx))
  refine ⟨?_, integral_congr_ae hAE⟩
  rw [withDensity_apply _ hQ, withDensity_apply _ hQ]
  exact lintegral_congr_ae (hAE.mono fun _ hx => congrArg ENNReal.ofReal hx)

private theorem protected_observation_congr_raw {U : Set E4} {f g e q : ℕ → E4 → ℝ}
    {fEnergy : E4 → ℝ} {index : ℕ → ℕ} {ψ : ℕ → E4 → E4}
    (hfg : ∀ n, EqOn (f n) (g n) U)
    (h : protectedObservedWindow U f e q fEnergy index ψ) :
    protectedObservedWindow U g e q fEnergy index ψ := by
  obtain ⟨hInt, hNonneg, hChange, R, hR, hWin⟩ := h
  refine ⟨hInt, hNonneg, hChange, R, hR, ?_⟩
  intro P
  obtain ⟨δ, hδ, hCompact, hMeas, hHalf, hImage, hEventually⟩ := hWin P
  refine ⟨δ, hδ, hCompact, hMeas, hHalf, hImage, ?_⟩
  intro pseq hole hp hh
  filter_upwards [hEventually pseq hole hp hh] with n hn
  obtain ⟨hAway, hWindow, hCut, hInside, hMass, hIntegral⟩ := hn
  obtain ⟨hMassEq, hIntegralEq⟩ :=
    energy_agrees_on_measurable_subset (hfg (index n)) (hImage n) hInside
  exact ⟨hAway, hWindow, hCut, hInside, hMassEq.symm.trans hMass, hIntegralEq.symm.trans hIntegral⟩

set_option maxHeartbeats 3000000 in
/-- The compact raw-energy bound suffices for a common separated extraction with the
original densities and protected windows on the inner plateau. -/
theorem the_same_compact_raw_energy_bounds_its_actual_separated_windows :
    ExpectedWholeB2699.{u} := by
  intro J _ _ ν E K₀ O U θ g₀ A weakJ fEnergy axis sourceIndex center radius
    raw e rawOnK μ μK μcut energy ψ q hν hE hK hUO hOK hθ hθRange hθOne hg hgPos
    hWeak hA hRawBudget hLower hRadius hSep hWindow relativeCenter scalePart compactCenter
  have hUK : U ⊆ K₀ := hUO.trans hOK
  have hRawIntegrable (n : ℕ) : IntegrableOn (raw n) K₀ (volume : Measure E4) :=
    (OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.the_actual_native_curvature_cutoff_keeps_its_own_energy
      K₀ U θ g₀ (A n) (weakJ n) hK hUK hθ hθRange hθOne hg hgPos (hA n) (hWeak n).2.1).1
  have hOnKIntegrable (n : ℕ) : Integrable (rawOnK n) (volume : Measure E4) :=
    (integrable_indicator_iff hK.measurableSet).2 (hRawIntegrable n)
  have hRawNonneg (n : ℕ) (x : E4) : 0 ≤ raw n x :=
    mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hOnKNonneg (n : ℕ) (x : E4) : 0 ≤ rawOnK n x := by
    by_cases hx : x ∈ K₀
    · simpa only [rawOnK, indicator_of_mem hx] using hRawNonneg n x
    · simp only [rawOnK, indicator_of_notMem hx, le_refl]
  have hBudget (n : ℕ) : μK n Set.univ ≤ ENNReal.ofReal E := by
    change (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (rawOnK n x)) Set.univ ≤ _
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hOnKIntegrable n) (Eventually.of_forall (hOnKNonneg n))]
    apply ENNReal.ofReal_le_ofReal
    change (∫ x, K₀.indicator (raw n) x) ≤ E
    rw [integral_indicator hK.measurableSet]
    exact hRawBudget n
  have hSame (n : ℕ) : EqOn (rawOnK n) (raw n) U :=
    fun _ hx => indicator_of_mem (hUK hx) _
  have hContained (n : ℕ) (Q : Set E4) (hQ : MeasurableSet Q) (hQU : Q ⊆ U) :
      μK n Q = μ n Q ∧ (∫ x in Q, rawOnK n x) = ∫ x in Q, raw n x :=
    energy_agrees_on_measurable_subset (hSame n) hQ hQU
  have hWindowOnK (i : J) : protectedObservedWindow U rawOnK e (q i) (fEnergy i) sourceIndex (ψ i) :=
    protected_observation_congr_raw (fun n _ hx => (hSame n hx).symm) (hWindow i)
  obtain ⟨subseq, collision, scaleLimit, centerLimit, hMono, hLimits, hCollisions, hRestrictedWindow,
    R, hR, hRescaling, hRestrictedWindows, hFinite, hCard, hSummed⟩ :=
    OriginalSeparatedRawWindowsUseTheirActualCommonSubsequence.the_same_separated_raw_windows_use_their_actual_common_subsequence.{u}
      J ν E U rawOnK e q fEnergy axis sourceIndex center radius
        hν hE hBudget hLower hRadius hSep hWindowOnK
  let sourceIndex' := sourceIndex ∘ subseq
  let q' := fun i n => q i (subseq n)
  let ψ' := fun i n => ψ i (subseq n)
  have hFullWindow (i : J) : protectedObservedWindow U raw e (q' i) (fEnergy i) sourceIndex' (ψ' i) :=
    protected_observation_congr_raw hSame (hRestrictedWindow i)
  have hFullWindows (I : Finset J) : ∃ δ : J → ℝ,
      let P := fun i => I.image (fun j => (collision i j).getD 0)
      let W := fun i => Metric.closedBall (0 : E4) (R i) \ ⋃ p ∈ P i, Metric.ball p (δ i)
      (∀ i ∈ I, 0 < δ i ∧ IsCompact (W i) ∧ MeasurableSet (W i) ∧
        energy i / 2 < ∫ x in W i, fEnergy i x) ∧
      ∀ᶠ n in atTop,
        (∀ i ∈ I,
          let K := ψ' i n '' W i
          MeasurableSet K ∧ K ⊆ U ∧
          μ (sourceIndex' n) K = μcut (sourceIndex' n) K ∧
          (∫ x in K, raw (sourceIndex' n) x) = (∫ x in K, e (sourceIndex' n) x) ∧
          energy i / 2 ≤ (∫ x in W i, q' i n x) ∧
          ENNReal.ofReal (energy i / 2) ≤ μ (sourceIndex' n) K) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (ψ' i n '' W i) (ψ' j n '' W j)) := by
    obtain ⟨δ, hGeometry, hEventually⟩ := hRestrictedWindows I
    refine ⟨δ, hGeometry, ?_⟩
    filter_upwards [hEventually] with n hn
    refine ⟨?_, hn.2⟩
    intro i hi
    obtain ⟨hMeas, hInside, hMass, hInt, hHalf, hLow⟩ := hn.1 i hi
    obtain ⟨hμ, hIntegral⟩ := hContained (sourceIndex' n) _ hMeas hInside
    exact ⟨hMeas, hInside, hμ.symm.trans hMass, hIntegral.symm.trans hInt, hHalf,
      hLow.trans_eq hμ⟩
  refine ⟨(fun n => ⟨hOnKIntegrable n, hBudget n, hContained n⟩), subseq, collision,
    scaleLimit, centerLimit, hMono, hLimits, hCollisions, hFullWindow, R, hR, hRescaling,
    hFullWindows, hFinite, hCard, ?_⟩
  intro I
  obtain ⟨δ, _, hEventually⟩ := hFullWindows I
  obtain ⟨n, hImage, hDisjoint⟩ := hEventually.exists
  obtain ⟨_, _, _, _, hSum⟩ := hSummed I
  let P := fun i => I.image (fun j => (collision i j).getD 0)
  let W := fun i => Metric.closedBall (0 : E4) (R i) \ ⋃ p ∈ P i, Metric.ball p (δ i)
  refine ⟨sourceIndex' n, (fun i => ψ' i n '' W i), ?_, hDisjoint, hSum⟩
  intro i hi
  obtain ⟨hMeas, hInside, hEqual, _, _, hLow⟩ := hImage i hi
  exact ⟨hMeas, hInside, hEqual, hLow⟩


end KnotHolonomy.ProofExecution20261113.OriginalCompactRawEnergyBoundsItsActualSeparatedWindows
