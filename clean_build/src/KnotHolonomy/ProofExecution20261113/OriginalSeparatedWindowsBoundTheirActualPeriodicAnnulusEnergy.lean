import KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsLeaveTheirActualPhysicalEnergyRemainder

noncomputable section

open Set Filter MeasureTheory
open scoped Classical _root_.Topology ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsBoundTheirActualPeriodicAnnulusEnergy

universe u

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open private protectedObservedWindow from
  KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalPuncturedMassWholeType

set_option linter.unusedVariables false in
def ExpectedWholeB2723 : Prop :=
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
      ∃ I : Finset J, (∀ i, i ∈ I) ∧
        let total := ∑ i ∈ I, energy i
        let countRegular := (I.filter (fun i => axis i = false)).card
        let countAxis := (I.filter (fun i => axis i = true)).card
        countRegular + countAxis = I.card ∧
        (4 * Real.pi ^ 2) * (countRegular : ℝ) +
          (4 * Real.pi ^ 2 / (ν : ℝ)) * (countAxis : ℝ) ≤ total ∧
        total ≤ E ∧
        (E < 4 * Real.pi ^ 2 / (ν : ℝ) → I = ∅) ∧
        (∀ δ > 0, ∃ R d : J → ℝ,
          let P := fun i => I.image (fun j => (collision i j).getD 0)
          let W := fun i => Metric.closedBall (0 : E4) (R i) \
            ⋃ p ∈ P i, Metric.ball p (d i)
          let K := fun i n => ψ' i n '' W i
          let union := fun n => ⋃ i ∈ I, K i n
          (∀ i ∈ I, 1 < R i ∧ 0 < d i ∧ IsCompact (W i) ∧ MeasurableSet (W i)) ∧
          (∀ᶠ n in atTop,
            (∀ i ∈ I, MeasurableSet (K i n) ∧ K i n ⊆ U) ∧
            (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i n) (K j n)) ∧
            MeasurableSet (union n) ∧ union n ⊆ U ∧
            μK (sourceIndex' n) (union n) = μ (sourceIndex' n) (union n) ∧
            μ (sourceIndex' n) (union n) = μcut (sourceIndex' n) (union n) ∧
            μ (sourceIndex' n) (union n) = ∑ i ∈ I, μ (sourceIndex' n) (K i n) ∧
            (∫ x in union n, raw (sourceIndex' n) x) =
              (∫ x in union n, e (sourceIndex' n) x) ∧
            (∫ x in union n, raw (sourceIndex' n) x) =
              ∑ i ∈ I, ∫ x in K i n, raw (sourceIndex' n) x ∧
            total - δ ≤ (∫ x in union n, raw (sourceIndex' n) x) ∧
            (∫ x in K₀, raw (sourceIndex' n) x) =
              (∫ x in union n, raw (sourceIndex' n) x) +
                (∫ x in K₀ \ union n, raw (sourceIndex' n) x) ∧
            0 ≤ (∫ x in K₀ \ union n, raw (sourceIndex' n) x) ∧
            (∫ x in K₀ \ union n, raw (sourceIndex' n) x) ≤ E - total + δ) ∧
          (∀ (axisEdge : Bool) (neck : ℕ → Set E4) (L : ℕ → ℕ)
            (cs : ∀ n, Fin (L n + 1) → ℝ) (period : ∀ n, Fin (L n + 1) → ℤ)
            (η leftCap rightCap plusMass physVol : ℕ → ℝ) (Cc Cs Cf M : ℝ),
            0 ≤ Cc → 0 ≤ Cs → 0 ≤ Cf → 0 ≤ M →
            Tendsto η atTop (𝓝 0) → Tendsto physVol atTop (𝓝 0) →
            let coverDegree := if axisEdge then (ν : ℝ) else 1
            let Y := fun n => ∫ x in neck n, raw (sourceIndex' n) x
            (∀ᶠ n in atTop,
              MeasurableSet (neck n) ∧ neck n ⊆ K₀ \ union n ∧
              0 ≤ η n ∧ 0 ≤ leftCap n ∧ 0 ≤ rightCap n ∧ 0 ≤ plusMass n ∧
              leftCap n + rightCap n ≤ Cf * η n ∧ plusMass n ≤ M ^ 2 * physVol n ∧
              (∀ k, |cs n k - (period n k : ℝ)| ≤ Cc * η n) ∧
              (∀ k : Fin (L n), |cs n k.succ - cs n k.castSucc| ≤ Cs * η n) ∧
              coverDegree * Y n =
                (4 * Real.pi ^ 2) * (cs n (Fin.last (L n)) - cs n 0) +
                  2 * plusMass n + leftCap n + rightCap n) →
            (∀ᶠ n in atTop,
              (∀ k, period n k = period n 0) ∧
              |cs n (Fin.last (L n)) - cs n 0| ≤ 2 * Cc * η n ∧
              0 ≤ Y n ∧ Y n ≤ ∫ x in K₀ \ union n, raw (sourceIndex' n) x ∧
              coverDegree * Y n ≤
                ((4 * Real.pi ^ 2) * (2 * Cc) + Cf) * η n + 2 * M ^ 2 * physVol n) ∧
            Tendsto Y atTop (𝓝 0)))

private theorem period_eq_of_real_abs_sub_lt_one {a b : ℤ}
    (h : |(a : ℝ) - (b : ℝ)| < 1) : a = b := by
  have hBounds := abs_lt.mp h
  have hLower : (-1 : ℤ) < a - b := by exact_mod_cast hBounds.1
  have hUpper : a - b < (1 : ℤ) := by exact_mod_cast hBounds.2
  omega

private theorem period_constant_and_endpoint_gap
    {L : ℕ} (cs : Fin (L + 1) → ℝ) (period : Fin (L + 1) → ℤ)
    (Cc Cs η : ℝ)
    (hClose : ∀ k, |cs k - (period k : ℝ)| ≤ Cc * η)
    (hStep : ∀ k : Fin L, |cs k.succ - cs k.castSucc| ≤ Cs * η)
    (hSmall : (2 * Cc + Cs) * η < 1) :
    (∀ k, period k = period 0) ∧ |cs (Fin.last L) - cs 0| ≤ 2 * Cc * η := by
  have hAdjacent (k : Fin L) : period k.succ = period k.castSucc := by
    apply period_eq_of_real_abs_sub_lt_one
    have hTop : |(period k.succ : ℝ) - cs k.succ| ≤ Cc * η := by
      rw [abs_sub_comm]
      exact hClose k.succ
    calc
      |(period k.succ : ℝ) - (period k.castSucc : ℝ)| ≤
          |(period k.succ : ℝ) - cs k.succ| +
            |cs k.succ - (period k.castSucc : ℝ)| := abs_sub_le _ _ _
      _ ≤ Cc * η + (|cs k.succ - cs k.castSucc| +
            |cs k.castSucc - (period k.castSucc : ℝ)|) :=
        add_le_add hTop (abs_sub_le _ _ _)
      _ ≤ Cc * η + (Cs * η + Cc * η) :=
        add_le_add le_rfl (add_le_add (hStep k) (hClose k.castSucc))
      _ = (2 * Cc + Cs) * η := by ring
      _ < 1 := hSmall
  have hConstant (k : Fin (L + 1)) : period k = period 0 := by
    induction k using Fin.induction with
    | zero => rfl
    | succ k ih => exact (hAdjacent k).trans ih
  have hLast : |cs (Fin.last L) - (period 0 : ℝ)| ≤ Cc * η := by
    simpa only [hConstant (Fin.last L)] using hClose (Fin.last L)
  have hZero : |(period 0 : ℝ) - cs 0| ≤ Cc * η := by
    rw [abs_sub_comm]
    exact hClose 0
  refine ⟨hConstant, ?_⟩
  calc
    |cs (Fin.last L) - cs 0| ≤
        |cs (Fin.last L) - (period 0 : ℝ)| + |(period 0 : ℝ) - cs 0| := abs_sub_le _ _ _
    _ ≤ Cc * η + Cc * η := add_le_add hLast hZero
    _ = 2 * Cc * η := by ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem the_same_separated_windows_bound_their_actual_periodic_annulus_energy :
    ExpectedWholeB2723.{u} := by
  intro J _ _ ν E K₀ O U θ g₀ A weakJ fEnergy axis sourceIndex center radius
    raw e rawOnK μ μK μcut energy ψ q hν hE hK hUO hOK hθ hθRange hθOne hg hgPos
    hWeak hA hRawBudget hLower hRadius hSep hWindow hf hLocal hEventuallyInside
    relativeCenter scalePart compactCenter
  obtain ⟨subseq, collision, scaleLimit, centerLimit, hMono, hLimits, hCollisions, hProtected,
    I, hMem, hCount, hFloors, hBudget, hEmpty, hWindows⟩ :=
    OriginalSeparatedWindowsLeaveTheirActualPhysicalEnergyRemainder.the_same_separated_windows_leave_their_actual_physical_energy_remainder.{u}
      J ν E K₀ O U θ g₀ A weakJ fEnergy axis sourceIndex center radius
      hν hE hK hUO hOK hθ hθRange hθOne hg hgPos hWeak hA hRawBudget
      hLower hRadius hSep hWindow hf hLocal hEventuallyInside
  refine ⟨subseq, collision, scaleLimit, centerLimit, hMono, hLimits, hCollisions, hProtected,
    I, hMem, hCount, hFloors, hBudget, hEmpty, ?_⟩
  intro δ hδ
  obtain ⟨R, d, hGeometry, hRemainder⟩ := hWindows δ hδ
  refine ⟨R, d, ?_⟩
  intro P W K union
  refine ⟨hGeometry, hRemainder, ?_⟩
  intro axisEdge neck L cs period η leftCap rightCap plusMass physVol Cc Cs Cf M
    _ _ _ _ hη hVol coverDegree Y hEdge
  let sourceIndex' := sourceIndex ∘ subseq
  have hInt (n : ℕ) : IntegrableOn (raw n) K₀ (volume : Measure E4) :=
    (OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.the_actual_native_curvature_cutoff_keeps_its_own_energy
      K₀ U θ g₀ (A n) (weakJ n) hK (hUO.trans hOK) hθ hθRange hθOne hg hgPos
      (hA n) (hWeak n).2.1).1
  have hRawNonneg (n : ℕ) (x : E4) : 0 ≤ raw n x :=
    mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hCoverDegree : 0 < coverDegree := by
    have hReal : 0 < (ν : ℝ) := by exact_mod_cast hν
    cases axisEdge <;> simp [coverDegree, hReal]
  have hSmallT : Tendsto (fun n => (2 * Cc + Cs) * η n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hη.const_mul (2 * Cc + Cs)
  have hSmall : ∀ᶠ n in atTop, (2 * Cc + Cs) * η n < 1 :=
    (tendsto_order.mp hSmallT).2 1 zero_lt_one
  let bound := fun n => ((4 * Real.pi ^ 2) * (2 * Cc) + Cf) * η n + 2 * M ^ 2 * physVol n
  have hEventually :
      ∀ᶠ n in atTop,
        (∀ k, period n k = period n 0) ∧
        |cs n (Fin.last (L n)) - cs n 0| ≤ 2 * Cc * η n ∧
        0 ≤ Y n ∧ Y n ≤ ∫ x in K₀ \ union n, raw (sourceIndex' n) x ∧
        coverDegree * Y n ≤ bound n := by
    filter_upwards [hEdge, hSmall] with n hn hnSmall
    obtain ⟨_, hSubset, _, _, _, _, hCaps, hPlus, hNear, hStep, hIdentity⟩ := hn
    obtain ⟨hPeriod, hEndpoints⟩ :=
      period_constant_and_endpoint_gap (cs n) (period n) Cc Cs (η n) hNear hStep hnSmall
    let m := sourceIndex' n
    have hYNonneg : 0 ≤ Y n := integral_nonneg (hRawNonneg m)
    have hYLe : Y n ≤ ∫ x in K₀ \ union n, raw m x := by
      exact setIntegral_mono_set ((hInt m).mono_set sdiff_subset)
        (Eventually.of_forall (hRawNonneg m)) (Eventually.of_forall fun _ hx => hSubset hx)
    have hDelta : cs n (Fin.last (L n)) - cs n 0 ≤ 2 * Cc * η n :=
      (le_abs_self _).trans hEndpoints
    have hCsBound :
        (4 * Real.pi ^ 2) * (cs n (Fin.last (L n)) - cs n 0) ≤
          (4 * Real.pi ^ 2) * (2 * Cc * η n) :=
      mul_le_mul_of_nonneg_left hDelta (by positivity)
    have hPlusBound : 2 * plusMass n ≤ 2 * (M ^ 2 * physVol n) :=
      mul_le_mul_of_nonneg_left hPlus (by norm_num)
    refine ⟨hPeriod, hEndpoints, hYNonneg, hYLe, ?_⟩
    calc
      coverDegree * Y n =
          (4 * Real.pi ^ 2) * (cs n (Fin.last (L n)) - cs n 0) +
            2 * plusMass n + leftCap n + rightCap n := hIdentity
      _ = (4 * Real.pi ^ 2) * (cs n (Fin.last (L n)) - cs n 0) +
            2 * plusMass n + (leftCap n + rightCap n) := by ring
      _ ≤ (4 * Real.pi ^ 2) * (2 * Cc * η n) + 2 * (M ^ 2 * physVol n) + Cf * η n :=
        add_le_add (add_le_add hCsBound hPlusBound) hCaps
      _ = bound n := by dsimp [bound]; ring
  have hMajorant : Tendsto (fun n => bound n / coverDegree) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, zero_div, bound] using
      ((hη.const_mul ((4 * Real.pi ^ 2) * (2 * Cc) + Cf)).add
        (hVol.const_mul (2 * M ^ 2))).div_const coverDegree
  refine ⟨hEventually, squeeze_zero' (hEventually.mono fun _ hn => hn.2.2.1) ?_ hMajorant⟩
  filter_upwards [hEventually] with n hn
  apply (le_div_iff₀ hCoverDegree).mpr
  rw [mul_comm]
  exact hn.2.2.2.2

end KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsBoundTheirActualPeriodicAnnulusEnergy
