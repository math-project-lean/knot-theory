import KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsHaveTheirActualFullEnergyBudget

noncomputable section

open Set Filter MeasureTheory
open scoped Classical _root_.Topology ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsLeaveTheirActualPhysicalEnergyRemainder

universe u

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open private protectedObservedWindow from
  KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalPuncturedMassWholeType

set_option linter.unusedVariables false in
def ExpectedWholeB2710 : Prop :=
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
          ∀ᶠ n in atTop,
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
            (∫ x in K₀ \ union n, raw (sourceIndex' n) x) ≤ E - total + δ)


open private energy_agrees_on_measurable_subset from
  KnotHolonomy.ProofExecution20261113.OriginalCompactRawEnergyBoundsItsActualSeparatedWindows

private theorem compact_union_and_remainder {J : Type u} (I : Finset J)
    {K₀ U : Set E4} {K : J → Set E4} {raw e : E4 → ℝ} {lower : J → ℝ}
    (hUK : U ⊆ K₀) (hMeas : ∀ i ∈ I, MeasurableSet (K i))
    (hInside : ∀ i ∈ I, K i ⊆ U)
    (hDisjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j))
    (hInt : IntegrableOn raw K₀ (volume : Measure E4)) (hNonneg : ∀ x, 0 ≤ raw x)
    (hRawCut : EqOn raw e U)
    (hLower : ∀ i ∈ I, lower i ≤ ∫ x in K i, raw x) :
    let Q := ⋃ i ∈ I, K i
    let μ := (volume : Measure E4).withDensity (ENNReal.ofReal ∘ raw)
    let μK := (volume : Measure E4).withDensity (ENNReal.ofReal ∘ K₀.indicator raw)
    let μcut := (volume : Measure E4).withDensity (ENNReal.ofReal ∘ e)
    MeasurableSet Q ∧ Q ⊆ U ∧ μK Q = μ Q ∧ μ Q = μcut Q ∧
    μ Q = ∑ i ∈ I, μ (K i) ∧
    (∫ x in Q, raw x) = (∫ x in Q, e x) ∧
    (∫ x in Q, raw x) = (∑ i ∈ I, ∫ x in K i, raw x) ∧
    (∑ i ∈ I, lower i) ≤ (∫ x in Q, raw x) ∧
    (∫ x in K₀, raw x) = (∫ x in Q, raw x) + (∫ x in K₀ \ Q, raw x) ∧
    0 ≤ (∫ x in K₀ \ Q, raw x) := by
  intro Q μ μK μcut
  have hQ : MeasurableSet Q := Finset.measurableSet_biUnion I hMeas
  have hQU : Q ⊆ U := iUnion₂_subset hInside
  have hPairwise : (↑I : Set J).PairwiseDisjoint K := by
    intro i hi j hj hij
    exact hDisjoint i (Finset.mem_coe.mp hi) j (Finset.mem_coe.mp hj) hij
  have hSame : EqOn (K₀.indicator raw) raw U :=
    fun _ hx => indicator_of_mem (hUK hx) raw
  have hμK : μK Q = μ Q :=
    (energy_agrees_on_measurable_subset hSame hQ hQU).1
  obtain ⟨hμCut, hIntegralCut⟩ := energy_agrees_on_measurable_subset hRawCut hQ hQU
  have hMeasureSum : μ Q = ∑ i ∈ I, μ (K i) := measure_biUnion_finset hPairwise hMeas
  have hIntegralSum : (∫ x in Q, raw x) = ∑ i ∈ I, ∫ x in K i, raw x :=
    integral_biUnion_finset I hMeas hPairwise
      (fun i hi => hInt.mono_set ((hInside i hi).trans hUK))
  have hTotalLower : (∑ i ∈ I, lower i) ≤ ∫ x in Q, raw x := by
    rw [hIntegralSum]
    exact Finset.sum_le_sum hLower
  have hSplit : (∫ x in K₀, raw x) = (∫ x in Q, raw x) + (∫ x in K₀ \ Q, raw x) := by
    rw [setIntegral_sdiff hQ hInt (hQU.trans hUK)]
    ring
  exact ⟨hQ, hQU, hμK, hμCut, hMeasureSum, hIntegralCut, hIntegralSum, hTotalLower, hSplit,
    integral_nonneg hNonneg⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The same separated bubble images leave the exact complementary integral
inside the original compact physical window. -/
theorem the_same_separated_windows_leave_their_actual_physical_energy_remainder :
    ExpectedWholeB2710.{u} := by
  intro J _ _ ν E K₀ O U θ g₀ A weakJ fEnergy axis sourceIndex center radius
    raw e rawOnK μ μK μcut energy ψ q hν hE hK hUO hOK hθ hθRange hθOne hg hgPos
    hWeak hA hRawBudget hLower hRadius hSep hWindow hf hLocal hEventuallyInside
    relativeCenter scalePart compactCenter
  obtain ⟨subseq, collision, scaleLimit, centerLimit, hMono, hLimits, hCollisions, hProtected,
    hWindows, hBudget, hFinite, _⟩ :=
    OriginalSeparatedWindowsHaveTheirActualFullEnergyBudget.the_same_separated_windows_have_their_actual_full_energy_budget.{u}
      J ν E K₀ O U θ g₀ A weakJ fEnergy axis sourceIndex center radius
      hν hE hK hUO hOK hθ hθRange hθOne hg hgPos hWeak hA hRawBudget
      hLower hRadius hSep hWindow hf hLocal hEventuallyInside
  have hUK : U ⊆ K₀ := hUO.trans hOK
  have hCutoff (n : ℕ) :=
    OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.the_actual_native_curvature_cutoff_keeps_its_own_energy
      K₀ U θ g₀ (A n) (weakJ n) hK hUK hθ hθRange hθOne hg hgPos (hA n) (hWeak n).2.1
  have hNonneg (n : ℕ) (x : E4) : 0 ≤ raw n x :=
    mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  let : Finite J := hFinite
  let : Fintype J := Fintype.ofFinite J
  let I : Finset J := Finset.univ
  let total := ∑ i ∈ I, energy i
  let regular := I.filter (fun i => axis i = false)
  let axial := I.filter (fun i => axis i = true)
  let base := 4 * Real.pi ^ 2
  let quantum := base / (ν : ℝ)
  have hνone : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  have hQuantumLe : quantum ≤ base := div_le_self (by dsimp [base]; positivity) hνone
  have hRegularFloor (i : J) (hi : i ∈ regular) : base ≤ energy i := by
    have h := (Finset.mem_filter.mp hi).2
    simpa only [base, h, Bool.false_eq_true, ↓reduceIte] using hLower i
  have hAxisFloor (i : J) (hi : i ∈ axial) : quantum ≤ energy i := by
    have h := (Finset.mem_filter.mp hi).2
    simpa only [quantum, base, h, ↓reduceIte] using hLower i
  have hEnergyFloor (i : J) : quantum ≤ energy i := by
    cases hAxis : axis i
    · exact hQuantumLe.trans (by simpa only [base, hAxis, Bool.false_eq_true, ↓reduceIte] using hLower i)
    · simpa only [quantum, base, hAxis, ↓reduceIte] using hLower i
  have hRegionsDisjoint : Disjoint regular axial := by
    refine Finset.disjoint_left.mpr fun i hreg hax => ?_
    exact Bool.false_ne_true ((Finset.mem_filter.mp hreg).2.symm.trans (Finset.mem_filter.mp hax).2)
  have hRegionsCover : regular ∪ axial = I := by
    ext i
    cases hAxis : axis i <;> simp [regular, axial, hAxis]
  have hCount : regular.card + axial.card = I.card :=
    (Finset.card_union_of_disjoint hRegionsDisjoint).symm.trans (congrArg Finset.card hRegionsCover)
  have hEnergySplit : (∑ i ∈ regular, energy i) + (∑ i ∈ axial, energy i) = total := by
    rw [← Finset.sum_union hRegionsDisjoint, hRegionsCover]
  have hCountsFloor : base * (regular.card : ℝ) + quantum * (axial.card : ℝ) ≤ total := by
    calc
      base * (regular.card : ℝ) + quantum * (axial.card : ℝ) =
          (∑ _i ∈ regular, base) + (∑ _i ∈ axial, quantum) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ (∑ i ∈ regular, energy i) + (∑ i ∈ axial, energy i) :=
        add_le_add (Finset.sum_le_sum hRegularFloor) (Finset.sum_le_sum hAxisFloor)
      _ = total := hEnergySplit
  have hEmpty (hSmall : E < quantum) : I = ∅ := by
    by_contra hNonempty
    obtain ⟨i, _⟩ := Finset.nonempty_iff_ne_empty.mpr hNonempty
    have hIndividual : energy i ≤ E := by simpa only [Finset.sum_singleton] using hBudget {i}
    exact (not_lt_of_ge ((hEnergyFloor i).trans hIndividual)) hSmall
  refine ⟨subseq, collision, scaleLimit, centerLimit, hMono, hLimits, hCollisions, hProtected,
    I, (fun _ => Finset.mem_univ _), hCount, hCountsFloor, hBudget I, hEmpty, ?_⟩
  intro δ hδ
  let ε := δ / ((I.card : ℝ) + 1)
  have hDenom : 0 < (I.card : ℝ) + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hDenom
  have hMul : ε * ((I.card : ℝ) + 1) = δ := div_mul_cancel₀ _ hDenom.ne'
  have hSumLower : total - δ ≤ ∑ i ∈ I, (energy i - ε) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    change total - δ ≤ total - (I.card : ℝ) * ε
    nlinarith [hε.le]
  obtain ⟨R, d, hWindowGeometry, _, hEventually⟩ := hWindows I ε hε
  let sourceIndex' := sourceIndex ∘ subseq
  let q' := fun i n => q i (subseq n)
  let ψ' := fun i n => ψ i (subseq n)
  let P := fun i => I.image (fun j => (collision i j).getD 0)
  let W := fun i => Metric.closedBall (0 : E4) (R i) \ ⋃ p ∈ P i, Metric.ball p (d i)
  refine ⟨R, d, (fun i hi => ⟨(hWindowGeometry i hi).1, (hWindowGeometry i hi).2.1,
    (hWindowGeometry i hi).2.2.1, (hWindowGeometry i hi).2.2.2.1⟩), ?_⟩
  filter_upwards [hEventually] with n hn
  let m := sourceIndex' n
  let K := fun i => ψ' i n '' W i
  let Q := ⋃ i ∈ I, K i
  have hMeas (i : J) (hi : i ∈ I) : MeasurableSet (K i) := (hn.1 i hi).1
  have hInside (i : J) (hi : i ∈ I) : K i ⊆ U := (hn.1 i hi).2.1
  have hIndividualLower (i : J) (hi : i ∈ I) : energy i - ε ≤ ∫ x in K i, raw m x := by
    obtain ⟨_, _, _, _, hRawCut, hQ, _⟩ := hn.1 i hi
    have hChange : (∫ x in W i, q' i n x) = ∫ x in K i, e m x :=
      (hProtected i).2.2.1 n (W i) (hWindowGeometry i hi).2.2.2.1
    exact hQ.trans_eq (hChange.trans hRawCut.symm)
  have hSplit := compact_union_and_remainder I hUK hMeas hInside hn.2 (hCutoff m).1
    (hNonneg m) (fun x hx => ((hCutoff m).2.2.2.2.1 hx).symm) hIndividualLower
  obtain ⟨hQ, hQU, hμK, hμCut, hμSum, hIntCut, hIntSum, hMass, hPartition, hNonnegRemainder⟩ := hSplit
  have hCaptured : total - δ ≤ ∫ x in Q, raw m x := hSumLower.trans hMass
  have hRemainder : (∫ x in K₀ \ Q, raw m x) ≤ E - total + δ := by
    linarith [hRawBudget m, hCaptured, hPartition]
  exact ⟨(fun i hi => ⟨hMeas i hi, hInside i hi⟩), hn.2, hQ, hQU, hμK, hμCut,
    hμSum, hIntCut, hIntSum, hCaptured, hPartition, hNonnegRemainder, hRemainder⟩


end KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsLeaveTheirActualPhysicalEnergyRemainder
