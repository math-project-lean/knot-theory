import KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsHaveTheirActualFullEnergyBudget
import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeCutsPreserveTheirActualChargeBudget

noncomputable section

open Set Filter MeasureTheory
open scoped Classical _root_.Topology ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsSupplyTheirActualCutChargeIndexBudget

universe u

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open private protectedObservedWindow from
  KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalPuncturedMassWholeType

set_option linter.unusedVariables false in
def ExpectedWholeB2713 : Prop :=
  ∀ (J : Type u) [DecidableEq J] [Countable J] [Fintype J]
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
      Finite J ∧ (Nat.card J : ℝ) ≤ E / (4 * Real.pi ^ 2 / (ν : ℝ)) ∧
      (∀ cuts : Finset J, ∃ (n : ℕ) (R δ : J → ℝ),
        let P := fun i => cuts.image (fun j => (collision i j).getD 0)
        let W := fun i => Metric.closedBall (0 : E4) (R i) \
          ⋃ p ∈ P i, Metric.ball p (δ i)
        let K := fun i => ψ' i n '' W i
        (∀ i ∈ cuts, IsCompact (W i) ∧ MeasurableSet (K i) ∧ K i ⊆ U ∧
          μK (sourceIndex' n) (K i) = μ (sourceIndex' n) (K i) ∧
          ENNReal.ofReal (energy i / 2) ≤ μK (sourceIndex' n) (K i)) ∧
        (∀ i ∈ cuts, ∀ j ∈ cuts, i ≠ j → Disjoint (K i) (K j))) ∧
      ∀ (ell : ℕ) (k m : J → ℤ),
        (∀ i, if axis i then 0 ≤ k i ∧ 0 ≤ k i + m i ∧ (k i ≠ 0 ∨ m i ≠ 0)
          else 1 ≤ k i ∧ m i = 0) →
        let ω : ℝ := (ell : ℝ) / (ν : ℝ)
        (∀ i, energy i = 4 * Real.pi ^ 2 * ((k i : ℝ) + 2 * ω * (m i : ℝ))) →
        ∀ (nParts nFaces : ℕ)
          (left right : Fin nFaces → Fin nParts) (part : J → Fin nParts)
          (T₃ T₁ : Fin nFaces → ℝ) (kb kr mb mr : Fin nParts → ℤ),
          (∀ f, left f ≠ right f) →
          (∀ p : Fin nParts,
            (kb p : ℝ) - (kr p : ℝ) =
              (∑ b ∈ Finset.univ.filter (fun b => part b = p), (k b : ℝ)) +
              (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₃ f) -
              (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₃ f)) →
          (∀ p : Fin nParts,
            (mb p : ℝ) - (mr p : ℝ) =
              (∑ b ∈ Finset.univ.filter (fun b => part b = p), (m b : ℝ)) +
              (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₁ f) -
              (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₁ f)) →
          let Δk : ℤ := (∑ p : Fin nParts, kb p) - (∑ p : Fin nParts, kr p)
          let Δm : ℤ := (∑ p : Fin nParts, mb p) - (∑ p : Fin nParts, mr p)
          let Δκ := (Δk : ℝ) + 2 * ω * (Δm : ℝ)
          let Δμ : ℤ := 2 * Δm
          let loss := 8 * Δκ + 2 * (1 - 4 * ω) * (Δμ : ℝ)
          let aCount := (Finset.univ.filter (fun i : J => axis i = true)).card
          let oCount := (Finset.univ.filter (fun i : J => axis i = false)).card
          Δk = (∑ i : J, k i) ∧
          Δm = (∑ i ∈ Finset.univ.filter (fun i : J => axis i = true), m i) ∧
          (∑ i : J, energy i) = 4 * Real.pi ^ 2 * Δκ ∧
          4 * Real.pi ^ 2 * Δκ ≤ E ∧
          loss = (8 * Δk + 4 * Δm : ℤ) ∧
          aCount + oCount = Fintype.card J ∧
          4 * (aCount : ℝ) + 8 * (oCount : ℝ) ≤ loss ∧
          4 * (Fintype.card J : ℝ) ≤ loss ∧
          (Fintype.card J : ℝ) ≤ E / (4 * Real.pi ^ 2 / (ν : ℝ)) ∧
          (loss < 4 → IsEmpty J) ∧
          ∀ (iBefore iResidual : ℤ), ((iBefore - iResidual : ℤ) : ℝ) = loss →
            (4 * (aCount : ℤ) + 8 * (oCount : ℤ) ≤ iBefore - iResidual) ∧
            (iBefore - iResidual < 4 → IsEmpty J)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The selected physical windows give the protected regions for the same cut-charge index budget. -/
theorem the_same_separated_windows_supply_their_actual_cut_charge_index_budget :
    ExpectedWholeB2713.{u} := by
  intro J _ _ _ ν E K₀ O U θ g₀ A weakJ fEnergy axis sourceIndex center radius
    raw e rawOnK μ μK μcut energy ψ q hν hE hK hUO hOK hθ hθRange hθOne hg hgPos
    hWeak hA hRawBudget hLower hRadius hSep hWindow hf hLocal hEventuallyInside
    relativeCenter scalePart compactCenter
  obtain ⟨subseq, collision, scaleLimit, centerLimit, hMono, hLimits, hCollisions,
      hProtected, hWindows, hBudget, hFinite, hCard⟩ :=
    OriginalSeparatedWindowsHaveTheirActualFullEnergyBudget.the_same_separated_windows_have_their_actual_full_energy_budget.{u}
      J ν E K₀ O U θ g₀ A weakJ fEnergy axis sourceIndex center radius
      hν hE hK hUO hOK hθ hθRange hθOne hg hgPos hWeak hA hRawBudget hLower hRadius hSep
      hWindow hf hLocal hEventuallyInside
  have hOnK :=
    (OriginalCompactRawEnergyBoundsItsActualSeparatedWindows.the_same_compact_raw_energy_bounds_its_actual_separated_windows.{u}
      J ν E K₀ O U θ g₀ A weakJ fEnergy axis sourceIndex center radius
      hν hE hK hUO hOK hθ hθRange hθOne hg hgPos hWeak hA hRawBudget hLower hRadius hSep
      hWindow).1
  have hMass (n : ℕ) : μK n Set.univ ≤ ENNReal.ofReal E := (hOnK n).2.1
  let sourceIndex' := sourceIndex ∘ subseq
  let ψ' := fun i n => ψ i (subseq n)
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
  have hHalf (cuts : Finset J) :
      ∃ (n : ℕ) (R δ : J → ℝ),
        let P := fun i => cuts.image (fun j => (collision i j).getD 0)
        let W := fun i => Metric.closedBall (0 : E4) (R i) \
          ⋃ p ∈ P i, Metric.ball p (δ i)
        let K := fun i => ψ' i n '' W i
        (∀ i ∈ cuts, IsCompact (W i) ∧ MeasurableSet (K i) ∧ K i ⊆ U ∧
          μK (sourceIndex' n) (K i) = μ (sourceIndex' n) (K i) ∧
          ENNReal.ofReal (energy i / 2) ≤ μK (sourceIndex' n) (K i)) ∧
        (∀ i ∈ cuts, ∀ j ∈ cuts, i ≠ j → Disjoint (K i) (K j)) := by
    obtain ⟨R, δ, hGeometry, _, hEventually⟩ := hWindows cuts (quantum / 2) (half_pos hQuantum)
    obtain ⟨n, hImages, hDisjoint⟩ := hEventually.exists
    refine ⟨n, R, δ, ?_, hDisjoint⟩
    intro i hi
    obtain ⟨hMeas, hInside, hSame, _, _, _, hLowerMass⟩ := hImages i hi
    refine ⟨(hGeometry i hi).2.2.1, hMeas, hInside, hSame, ?_⟩
    exact (ENNReal.ofReal_le_ofReal (by linarith [hEnergyGe i])).trans
      (hLowerMass.trans_eq hSame.symm)
  have hChargeProtected (cuts : Finset J) :
      ∃ (n : ℕ) (K : J → Set E4),
        (∀ i ∈ cuts, MeasurableSet (K i) ∧ ENNReal.ofReal (energy i / 2) ≤ μK n (K i)) ∧
        (∀ i ∈ cuts, ∀ j ∈ cuts, i ≠ j → Disjoint (K i) (K j)) := by
    obtain ⟨n, R, δ, hImages, hDisjoint⟩ := hHalf cuts
    let P := fun i => cuts.image (fun j => (collision i j).getD 0)
    let W := fun i => Metric.closedBall (0 : E4) (R i) \ ⋃ p ∈ P i, Metric.ball p (δ i)
    refine ⟨sourceIndex' n, (fun i => ψ' i n '' W i), ?_, hDisjoint⟩
    intro i hi
    exact ⟨(hImages i hi).2.1, (hImages i hi).2.2.2.2⟩
  refine ⟨subseq, collision, scaleLimit, centerLimit, hMono, hLimits, hCollisions, hProtected,
    hWindows, hBudget, hFinite, hCard, hHalf, ?_⟩
  intro ell k m hCharge ω hEnergyEq nParts nFaces left right part T₃ T₁ kb kr mb mr
    hLeftNeRight hStokesK hStokesM Δk Δm Δκ Δμ loss aCount oCount
  obtain ⟨hΔk, hΔm, hEnergySum, hLossEq, hCount, hLossLower, hCardLower,
      _, hEmpty, _, hIndex⟩ :=
    OriginalASDRelativeCutsPreserveTheirActualChargeBudget.the_same_original_relative_cuts_have_their_actual_charge_and_index_budget.{0, u}
      E4 J μK ν ell E hν hE hMass energy axis k m hLower hChargeProtected hCharge hEnergyEq
      nParts nFaces left right part T₃ T₁ kb kr mb mr hLeftNeRight hStokesK hStokesM
  have hChargeBudget : 4 * Real.pi ^ 2 * Δκ ≤ E := hEnergySum.symm.trans_le (hBudget Finset.univ)
  have hFintypeCard : (Fintype.card J : ℝ) ≤ E / quantum := by
    simpa only [Nat.card_eq_fintype_card] using hCard
  exact ⟨hΔk, hΔm, hEnergySum, hChargeBudget, hLossEq, hCount, hLossLower,
    hCardLower, hFintypeCard, hEmpty, hIndex⟩

end KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsSupplyTheirActualCutChargeIndexBudget
