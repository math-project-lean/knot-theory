import KnotHolonomy.ProofExecution20261113.OriginalCompactRawEnergyBoundsItsActualSeparatedWindows

noncomputable section

open Set Filter MeasureTheory
open scoped Classical _root_.Topology ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsHaveTheirActualFullEnergyBudget

universe u

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open private protectedObservedWindow from
  KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalPuncturedMassWholeType

set_option linter.unusedVariables false in
def ExpectedWholeB2706 : Prop :=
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
    (∀ i, Integrable (fEnergy i) (volume : Measure E4)) →
    (∀ i R, Tendsto
      (fun n => ∫ x in Metric.closedBall (0 : E4) R, ‖q i n x - fEnergy i x‖)
      atTop (𝓝 0)) →
    (∀ i R, ∀ᶠ n in atTop, ψ i n '' Metric.closedBall (0 : E4) R ⊆ U) →

    let relativeCenter := fun i j n =>
      (radius i n + radius j n)⁻¹ • (center j n - center i n)
    let scalePart := fun i j n => radius j n / (radius i n + radius j n)
    let compactCenter := fun i j n =>
      (1 + ‖relativeCenter i j n‖)⁻¹ • relativeCenter i j n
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
      (∀ (I : Finset J) (ε : ℝ), 0 < ε →
        ∃ (R δ : J → ℝ),
          let P := fun i => I.image (fun j => (collision i j).getD 0)
          let W := fun i => Metric.closedBall (0 : E4) (R i) \
            ⋃ p ∈ P i, Metric.ball p (δ i)
          (∀ i ∈ I, 1 < R i ∧ 0 < δ i ∧ IsCompact (W i) ∧ MeasurableSet (W i) ∧
            energy i - ε < ∫ x in W i, fEnergy i x) ∧
          (∀ i ∈ I, Tendsto (fun n => ∫ x in W i, q' i n x)
            atTop (𝓝 (∫ x in W i, fEnergy i x))) ∧
          ∀ᶠ n in atTop,
            (∀ i ∈ I,
              let K := ψ' i n '' W i
              MeasurableSet K ∧ K ⊆ U ∧
              μK (sourceIndex' n) K = μ (sourceIndex' n) K ∧
              μ (sourceIndex' n) K = μcut (sourceIndex' n) K ∧
              (∫ x in K, raw (sourceIndex' n) x) =
                ∫ x in K, e (sourceIndex' n) x ∧
              energy i - ε ≤ (∫ x in W i, q' i n x) ∧
              ENNReal.ofReal (energy i - ε) ≤ μ (sourceIndex' n) K) ∧
            (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (ψ' i n '' W i) (ψ' j n '' W j))) ∧
      (∀ I : Finset J, (∑ i ∈ I, energy i) ≤ E) ∧
      Finite J ∧ (Nat.card J : ℝ) ≤ E / (4 * Real.pi ^ 2 / (ν : ℝ))


open private bufferedWindow bufferedWindow_compact exists_bufferedWindow_mass
  local_integrals_tendsto eventually_avoids_moving_holes from
  KnotHolonomy.ProofExecution20261113.OriginalRoundBubbleKeepsItsActualPuncturedProtectedMass
open private far_affine_windows nested_affine_windows from
  KnotHolonomy.ProofExecution20261113.OriginalPuncturedBubbleWindowsSupplyTheirActualProtectedExtraction
open private energy_agrees_on_measurable_subset from
  KnotHolonomy.ProofExecution20261113.OriginalCompactRawEnergyBoundsItsActualSeparatedWindows

private theorem large_ball_captures_integrable_energy {f : E4 → ℝ} {lower : ℝ}
    (hf : Integrable f (volume : Measure E4))
    (hLower : lower < ∫ x, f x ∂(volume : Measure E4)) :
    ∃ R : ℝ, 1 < R ∧ lower < ∫ x in Metric.closedBall (0 : E4) R, f x := by
  let W := fun n : ℕ => Metric.closedBall (0 : E4) (n : ℝ)
  have hMono : Monotone W := fun _ _ h => Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)
  have hLimit := tendsto_setIntegral_of_monotone (s := W)
    (fun _ => Metric.isClosed_closedBall.measurableSet) hMono hf.integrableOn
  have hLimit' : Tendsto (fun n => ∫ x in W n, f x) atTop (𝓝 (∫ x, f x)) := by
    simpa only [W, Metric.iUnion_closedBall_nat, Measure.restrict_univ] using hLimit
  have hEventually : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
  obtain ⟨n, hn, hMass⟩ := (hEventually.and (hLimit'.eventually (Ioi_mem_nhds hLower))).exists
  exact ⟨(n : ℝ), by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hn), hMass⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The same observed subsequence yields protected windows capturing each finite
family to arbitrary precision in the original compact raw-energy budget. -/
theorem the_same_separated_windows_have_their_actual_full_energy_budget :
    ExpectedWholeB2706.{u} := by
  intro J _ _ ν E K₀ O U θ g₀ A weakJ fEnergy axis sourceIndex center radius
    raw e rawOnK μ μK μcut energy ψ q hν hE hK hUO hOK hθ hθRange hθOne hg hgPos
    hWeak hA hRawBudget hLower hRadius hSep hWindow hf hLocal hEventuallyInside
    relativeCenter scalePart compactCenter
  obtain ⟨hOnK, subseq, collision, scaleLimit, centerLimit, hMono, hLimits, hCollisions,
    hProtected, _, _, hRescale, _, hFinite, _, _⟩ :=
    OriginalCompactRawEnergyBoundsItsActualSeparatedWindows.the_same_compact_raw_energy_bounds_its_actual_separated_windows.{u}
      J ν E K₀ O U θ g₀ A weakJ fEnergy axis sourceIndex center radius
      hν hE hK hUO hOK hθ hθRange hθOne hg hgPos hWeak hA hRawBudget hLower hRadius hSep hWindow
  let c := fun i n => center i (subseq n)
  let r := fun i n => radius i (subseq n)
  let normalizedCenter := fun i j n => (r i n)⁻¹ • (c j n - c i n)
  let ratio := fun i j n => r j n / r i n
  let sourceIndex' := sourceIndex ∘ subseq
  let q' := fun i n => q i (subseq n)
  let ψ' := fun i n => ψ i (subseq n)
  have hr (i : J) (n : ℕ) : 0 < r i n := hRadius i (subseq n)
  have hCutSame (n : ℕ) : EqOn (raw n) (e n) U := by
    intro x hx
    change raw n x = K₀.indicator (fun y => θ y * raw n y) x
    rw [indicator_of_mem (hOK (hUO hx)), hθOne x hx, one_mul]
  have hOnKNonneg (n : ℕ) (x : E4) : 0 ≤ rawOnK n x := by
    change 0 ≤ K₀.indicator (raw n) x
    by_cases hx : x ∈ K₀
    · rw [indicator_of_mem hx]
      exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    · rw [indicator_of_notMem hx]
  have hWindows (I : Finset J) (ε : ℝ) (hε : 0 < ε) :
      ∃ (R δ : J → ℝ),
        let P := fun i => I.image (fun j => (collision i j).getD 0)
        let W := fun i => Metric.closedBall (0 : E4) (R i) \
          ⋃ p ∈ P i, Metric.ball p (δ i)
        (∀ i ∈ I, 1 < R i ∧ 0 < δ i ∧ IsCompact (W i) ∧ MeasurableSet (W i) ∧
          energy i - ε < ∫ x in W i, fEnergy i x) ∧
        (∀ i ∈ I, Tendsto (fun n => ∫ x in W i, q' i n x)
          atTop (𝓝 (∫ x in W i, fEnergy i x))) ∧
        ∀ᶠ n in atTop,
          (∀ i ∈ I,
            let K := ψ' i n '' W i
            MeasurableSet K ∧ K ⊆ U ∧
            μK (sourceIndex' n) K = μ (sourceIndex' n) K ∧
            μ (sourceIndex' n) K = μcut (sourceIndex' n) K ∧
            (∫ x in K, raw (sourceIndex' n) x) =
              ∫ x in K, e (sourceIndex' n) x ∧
            energy i - ε ≤ (∫ x in W i, q' i n x) ∧
            ENNReal.ofReal (energy i - ε) ≤ μ (sourceIndex' n) K) ∧
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (ψ' i n '' W i) (ψ' j n '' W j)) := by
    choose R hR hBallMass using fun i =>
      large_ball_captures_integrable_energy (hf i) (sub_lt_self (energy i) hε)
    let P (i : J) : Finset E4 := I.image (fun j => (collision i j).getD 0)
    choose δ hδ hFull using fun i =>
      exists_bufferedWindow_mass (R i) (energy i - ε) (P i) (hf i) (hBallMass i)
    let W (i : J) : Set E4 := bufferedWindow (R i) (P i) (δ i)
    have hWBall (i : J) : W i ⊆ Metric.closedBall 0 (R i) := sdiff_subset
    have hCompact (i : J) : IsCompact (W i) := bufferedWindow_compact (R i) (P i) (δ i)
    have hMeas (i : J) : MeasurableSet (W i) := (hCompact i).isClosed.measurableSet
    have hLimit (i : J) :
        Tendsto (fun n => ∫ x in W i, q' i n x) atTop (𝓝 (∫ x in W i, fEnergy i x)) :=
      local_integrals_tendsto (hWBall i) (hf i) (fun n => (hRescale i n).1)
        ((hLocal i (R i)).comp hMono.tendsto_atTop)
    have hOne (i : J) : ∀ᶠ n in atTop,
        let K := ψ' i n '' W i
        MeasurableSet K ∧ K ⊆ U ∧
        μK (sourceIndex' n) K = μ (sourceIndex' n) K ∧
        μ (sourceIndex' n) K = μcut (sourceIndex' n) K ∧
        (∫ x in K, raw (sourceIndex' n) x) = ∫ x in K, e (sourceIndex' n) x ∧
        energy i - ε ≤ (∫ x in W i, q' i n x) ∧
        ENNReal.ofReal (energy i - ε) ≤ μ (sourceIndex' n) K := by
      have hInside := hMono.tendsto_atTop.eventually (hEventuallyInside i (R i))
      have hMass := (tendsto_order.1 (hLimit i)).1 _ (hFull i)
      filter_upwards [hInside, hMass] with n hn hMassN
      let K := ψ' i n '' W i
      let m := sourceIndex' n
      have hψ : Continuous (ψ' i n) := continuous_const.add (continuous_id.const_smul (r i n))
      have hKm : MeasurableSet K := ((hCompact i).image hψ).isClosed.measurableSet
      have hKU : K ⊆ U := (Set.image_mono (hWBall i)).trans hn
      obtain ⟨hμK, hRawOnK⟩ := (hOnK m).2.2 K hKm hKU
      obtain ⟨hμCut, hRawCut⟩ := energy_agrees_on_measurable_subset (hCutSame m) hKm hKU
      have hReadMass : μK m K = ENNReal.ofReal (∫ x in W i, q' i n x) := by
        rw [(hRescale i n).2.2 (W i) (hMeas i)]
        change μK m K = ENNReal.ofReal (∫ x in K, e m x)
        rw [← hRawCut, ← hRawOnK]
        change (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (rawOnK m x)) K = _
        rw [withDensity_apply _ hKm]
        exact (ofReal_integral_eq_lintegral_ofReal (hOnK m).1.integrableOn
          (Eventually.of_forall (hOnKNonneg m))).symm
      exact ⟨hKm, hKU, hμK, hμCut, hRawCut, hMassN.le,
        (ENNReal.ofReal_le_ofReal hMassN.le).trans (hReadMass.symm.trans hμK).le⟩
    have hNested (i j : J) (hj : j ∈ I) (p : E4) (hCollision : collision i j = some p)
        (hCenter : Tendsto (normalizedCenter i j) atTop (𝓝 p))
        (hRatio : Tendsto (ratio i j) atTop (𝓝 0)) :
        ∀ᶠ n in atTop, Disjoint (ψ' i n '' W i) (ψ' j n '' W j) := by
      have hp : p ∈ P i :=
        Finset.mem_image.mpr ⟨j, hj, by simp [hCollision]⟩
      let pseq (v : E4) (n : ℕ) := if v = p then normalizedCenter i j n else v
      let hole (v : E4) (n : ℕ) := if v = p then ratio i j n * R j else 0
      have hpseq (v : E4) (_ : v ∈ P i) : Tendsto (pseq v) atTop (𝓝 v) := by
        by_cases hv : v = p
        · subst v
          simpa [pseq] using hCenter
        · simp [pseq, hv]
      have hhole (v : E4) (_ : v ∈ P i) : Tendsto (hole v) atTop (𝓝 0) := by
        by_cases hv : v = p
        · subst v
          have hProduct : Tendsto (fun n => ratio i j n * R j) atTop (𝓝 (0 * R j)) :=
            hRatio.mul tendsto_const_nhds
          simpa [hole] using hProduct
        · simp [hole, hv]
      have hMoving := eventually_avoids_moving_holes (R i) (P i) (hδ i) pseq hole hpseq hhole
      filter_upwards [hMoving] with n hn
      have hHole : Disjoint (W i)
          (Metric.closedBall (normalizedCenter i j n) (ratio i j n * R j)) := by
        simpa [pseq, hole] using hn p hp
      exact nested_affine_windows (hr i n) (hr j n) (hWBall j) hHole
    have hPairs : ∀ᶠ n in atTop, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        Disjoint (ψ' i n '' W i) (ψ' j n '' W j) := by
      refine (eventually_all_finset I).2 (fun i hi =>
        (eventually_all_finset I).2 (fun j hj => ?_))
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ hne => (hne hij).elim
      · have hPair : ∀ᶠ n in atTop, Disjoint (ψ' i n '' W i) (ψ' j n '' W j) := by
          rcases hCollisions i j hij with hFar | ⟨p, hp, hc, hn⟩ | ⟨p, hp, hc, hn⟩
          · exact far_affine_windows (c i) (c j) (r i) (r j)
              (R i) (R j) (W i) (W j) (hr i) (hr j) (hWBall i) (hWBall j) hFar
          · exact hNested i j hj p hp hc hn
          · exact (hNested j i hi p hp hc hn).mono fun _ h => h.symm
        exact hPair.mono fun _ h _ => h
    exact ⟨R, δ, (fun i _ => ⟨hR i, hδ i, hCompact i, hMeas i, hFull i⟩),
      (fun i _ => hLimit i), ((eventually_all_finset I).2 fun i _ => hOne i).and hPairs⟩
  let quantum := 4 * Real.pi ^ 2 / (ν : ℝ)
  have hνpos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hνone : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  have hQuantum : 0 < quantum := by
    dsimp only [quantum]
    positivity
  have hQuantumLe : quantum ≤ 4 * Real.pi ^ 2 := div_le_self (by positivity) hνone
  have hEnergyGe (i : J) : quantum ≤ energy i := by
    have h := hLower i
    cases hAxis : axis i <;> simp only [hAxis, Bool.false_eq_true, ↓reduceIte] at h
    · exact hQuantumLe.trans h
    · exact h
  have hApprox (I : Finset J) (ε : ℝ) (hε : 0 < ε) (hεq : ε ≤ quantum) :
      (∑ i ∈ I, (energy i - ε)) ≤ E := by
    obtain ⟨R, δ, _, _, hEventually⟩ := hWindows I ε hε
    obtain ⟨n, hImages, hDisjoint⟩ := hEventually.exists
    let W := fun i => bufferedWindow (R i) (I.image (fun j => (collision i j).getD 0)) (δ i)
    let K := fun i => ψ' i n '' W i
    let m := sourceIndex' n
    have hPairwise : (↑I : Set J).PairwiseDisjoint K := by
      intro i hi j hj hij
      exact hDisjoint i (Finset.mem_coe.mp hi) j (Finset.mem_coe.mp hj) hij
    have hLowerMass (i : J) (hi : i ∈ I) : ENNReal.ofReal (energy i - ε) ≤ μK m (K i) := by
      obtain ⟨_, _, hSame, _, _, _, hLow⟩ := hImages i hi
      exact hLow.trans_eq hSame.symm
    have hBound : ENNReal.ofReal (∑ i ∈ I, (energy i - ε)) ≤ ENNReal.ofReal E := by
      calc
        ENNReal.ofReal (∑ i ∈ I, (energy i - ε)) = ∑ i ∈ I, ENNReal.ofReal (energy i - ε) :=
          ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hεq.trans (hEnergyGe i)))
        _ ≤ ∑ i ∈ I, μK m (K i) := Finset.sum_le_sum hLowerMass
        _ = μK m (⋃ i ∈ I, K i) :=
          (measure_biUnion_finset hPairwise (fun i hi => (hImages i hi).1)).symm
        _ ≤ μK m Set.univ := measure_mono (Set.subset_univ _)
        _ ≤ ENNReal.ofReal E := (hOnK m).2.1
    exact (ENNReal.ofReal_le_ofReal_iff hE).mp hBound
  have hBudget (I : Finset J) : (∑ i ∈ I, energy i) ≤ E := by
    refine le_of_forall_pos_le_add fun τ hτ => ?_
    let ε := min quantum (τ / ((I.card : ℝ) + 1))
    have hDenom : 0 < (I.card : ℝ) + 1 := by positivity
    have hε : 0 < ε := lt_min hQuantum (div_pos hτ hDenom)
    have hεq : ε ≤ quantum := min_le_left _ _
    have hLoss : (I.card : ℝ) * ε ≤ τ := by
      have hεUpper : ε ≤ τ / ((I.card : ℝ) + 1) := min_le_right _ _
      have hMul := (le_div_iff₀ hDenom).mp hεUpper
      nlinarith [hε.le]
    have h := hApprox I ε hε hεq
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
    linarith
  have hCard : (Nat.card J : ℝ) ≤ E / quantum := by
    let : Finite J := hFinite
    let : Fintype J := Fintype.ofFinite J
    apply (le_div_iff₀ hQuantum).mpr
    calc
      (Nat.card J : ℝ) * quantum = ∑ i ∈ (Finset.univ : Finset J), quantum := by
        rw [Nat.card_eq_fintype_card, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ ∑ i ∈ (Finset.univ : Finset J), energy i :=
        Finset.sum_le_sum (fun i _ => hEnergyGe i)
      _ ≤ E := hBudget Finset.univ
  exact ⟨subseq, collision, scaleLimit, centerLimit, hMono, hLimits, hCollisions,
    hProtected, hWindows, hBudget, hFinite, hCard⟩


end KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsHaveTheirActualFullEnergyBudget
