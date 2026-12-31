import KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsSupplyTheirActualCutChargeIndexBudget

noncomputable section

open Set Filter MeasureTheory
open scoped Classical _root_.Topology ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsClassifyTheirActualTotalOneStableChain

universe u

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open private protectedObservedWindow from
  KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalPuncturedMassWholeType

set_option linter.unusedVariables false in
def ExpectedWholeB2719 : Prop :=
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
          (∀ (iBefore iResidual : ℤ), ((iBefore - iResidual : ℤ) : ℝ) = loss →
            (4 * (aCount : ℤ) + 8 * (oCount : ℤ) ≤ iBefore - iResidual) ∧
            (iBefore - iResidual < 4 → IsEmpty J)) ∧
          (∀ (nIn nOut nStationary : ℕ) (bodyR : Bool) (bodyIdx : ℤ)
            (incoming : Fin nIn → ℤ) (chain : Fin (nOut + 1) → Bool)
            (outgoing : Fin nOut → ℤ)
            (stationaryR : Fin nStationary → Bool)
            (stationaryK stationaryM stationaryIndex discardedMatch : Fin nStationary → ℤ),
            chain 0 = bodyR → chain (Fin.last nOut) = true →
            (if bodyR then (1 : ℤ) ≤ bodyIdx else 0 ≤ bodyIdx) →
            (∀ i, 1 ≤ incoming i ∧ incoming i % 4 = 3) →
            (∀ j, 1 ≤ outgoing j ∧
              (chain j.castSucc = true → chain j.succ = true → outgoing j % 4 = 3) ∧
              (chain j.castSucc = false → chain j.succ = false → outgoing j % 4 = 0)) →
            (∀ j, stationaryK j = 0 ∧ stationaryM j = 0 ∧
              stationaryIndex j = -(if stationaryR j then (1 : ℤ) else 0) ∧
              discardedMatch j = (if stationaryR j then (1 : ℤ) else 0)) →
            let matched := fun j : Fin nOut => if chain j.castSucc then (1 : ℤ) else 0
            let Ires := bodyIdx + (∑ i : Fin nIn, (incoming i + 1)) +
              ∑ j : Fin nOut, (outgoing j + matched j)
            let Iactual := Ires + ∑ j : Fin nStationary, (stationaryIndex j + discardedMatch j)
            (((1 - Iactual : ℤ) : ℝ) = loss) →
            (∑ j : Fin nStationary, stationaryK j) = 0 ∧
            (∑ j : Fin nStationary, stationaryM j) = 0 ∧
            Iactual = Ires ∧ 1 ≤ Ires ∧ IsEmpty J ∧
            Δk = 0 ∧ Δm = 0 ∧ loss = 0 ∧ Ires = 1 ∧ nIn = 0 ∧
            ((bodyR = true ∧ nOut = 0 ∧ bodyIdx = 1) ∨
             (bodyR = false ∧ nOut = 1 ∧ bodyIdx = 0 ∧
               ∀ j : Fin nOut, chain j.castSucc = false ∧ chain j.succ = true ∧
                 matched j = 0 ∧ outgoing j = 1)))


private theorem stable_chain_index
    (nIn nOut : ℕ) (bodyR : Bool) (bodyIdx : ℤ)
    (incoming : Fin nIn → ℤ) (chain : Fin (nOut + 1) → Bool) (outgoing : Fin nOut → ℤ)
    (hStart : chain 0 = bodyR) (hEnd : chain (Fin.last nOut) = true)
    (hBody : if bodyR then (1 : ℤ) ≤ bodyIdx else 0 ≤ bodyIdx)
    (hIncoming : ∀ i, 1 ≤ incoming i ∧ incoming i % 4 = 3)
    (hOutgoing : ∀ j, 1 ≤ outgoing j) :
    let matched := fun j : Fin nOut => if chain j.castSucc then (1 : ℤ) else 0
    let Ires := bodyIdx + (∑ i : Fin nIn, (incoming i + 1)) +
      ∑ j : Fin nOut, (outgoing j + matched j)
    1 ≤ Ires ∧
      (Ires = 1 → nIn = 0 ∧
        ((bodyR = true ∧ nOut = 0 ∧ bodyIdx = 1) ∨
         (bodyR = false ∧ nOut = 1 ∧ bodyIdx = 0 ∧
           ∀ j : Fin nOut, chain j.castSucc = false ∧ chain j.succ = true ∧
             matched j = 0 ∧ outgoing j = 1))) := by
  intro matched Ires
  let incomingCost := ∑ i : Fin nIn, (incoming i + 1)
  let outgoingCost := ∑ j : Fin nOut, (outgoing j + matched j)
  have hIn : 4 * (nIn : ℤ) ≤ incomingCost := calc
    _ = ∑ _ : Fin nIn, (4 : ℤ) := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      obtain ⟨hLower, hMod⟩ := hIncoming i
      omega
  have hOut : (nOut : ℤ) ≤ outgoingCost := calc
    _ = ∑ _ : Fin nOut, (1 : ℤ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      have hMatch : 0 ≤ matched j := by
        dsimp only [matched]
        split <;> decide
      have hLower := hOutgoing j
      omega
  have hBodyNonneg : 0 ≤ bodyIdx := by
    cases h : bodyR <;> simp [h] at hBody <;> omega
  have hNoEdgesR (hZero : nOut = 0) : bodyR = true := by
    have hLast : Fin.last nOut = (0 : Fin (nOut + 1)) := by
      apply Fin.ext
      change nOut = 0
      exact hZero
    exact hStart.symm.trans ((congrArg chain hLast).symm.trans hEnd)
  have hFloor : 1 ≤ bodyIdx + incomingCost + outgoingCost := by
    by_cases hZero : nOut = 0
    · have hLower : 1 ≤ bodyIdx := by simpa [hNoEdgesR hZero] using hBody
      omega
    · omega
  refine ⟨hFloor, ?_⟩
  intro hIndexOne
  have hTotal : bodyIdx + incomingCost + outgoingCost = 1 := hIndexOne
  refine ⟨by omega, ?_⟩
  by_cases hR : bodyR = true
  · have hLower : 1 ≤ bodyIdx := by simpa [hR] using hBody
    exact Or.inl ⟨hR, by omega, by omega⟩
  · have hC : bodyR = false := by cases bodyR <;> simp_all
    have hOutNonzero : nOut ≠ 0 := fun hZero => hR (hNoEdgesR hZero)
    have hOne : nOut = 1 := by omega
    have hOutgoingCost : outgoingCost = 1 := by omega
    refine Or.inr ⟨hC, hOne, by omega, ?_⟩
    intro j
    have hFirst : j.castSucc = (0 : Fin (nOut + 1)) := by
      apply Fin.ext
      have hjLt := j.isLt
      change j.val = 0
      omega
    have hLast : j.succ = Fin.last nOut := by
      apply Fin.ext
      have hjLt := j.isLt
      change j.val + 1 = nOut
      omega
    have hLeft : chain j.castSucc = false := (congrArg chain hFirst).trans (hStart.trans hC)
    have hRight : chain j.succ = true := (congrArg chain hLast).trans hEnd
    have hMatch : matched j = 0 := by simp [matched, hLeft]
    have hSingleton : (Finset.univ : Finset (Fin nOut)) = {j} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Fin.ext
      have hxLt := x.isLt
      have hjLt := j.isLt
      omega
    have hEdgeCost : outgoing j + matched j = 1 := by
      simpa only [outgoingCost, hSingleton, Finset.sum_singleton] using hOutgoingCost
    exact ⟨hLeft, hRight, hMatch, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The original cut-charge and index budget classifies the same marked total-one stable chain. -/
theorem the_same_separated_windows_classify_their_actual_total_one_stable_chain :
    ExpectedWholeB2719.{u} := by
  intro J _ _ _ ν E K₀ O U θ g₀ A weakJ fEnergy axis sourceIndex center radius
    raw e rawOnK μ μK μcut energy ψ q hν hE hK hUO hOK hθ hθRange hθOne hg hgPos
    hWeak hA hRawBudget hLower hRadius hSep hWindow hf hLocal hEventuallyInside
    relativeCenter scalePart compactCenter
  obtain ⟨subseq, collision, scaleLimit, centerLimit, hMono, hLimits, hCollisions, hProtected,
      hWindows, hBudget, hFinite, hCard, hHalf, hChargeBudget⟩ :=
    OriginalSeparatedWindowsSupplyTheirActualCutChargeIndexBudget.the_same_separated_windows_supply_their_actual_cut_charge_index_budget.{u}
      J ν E K₀ O U θ g₀ A weakJ fEnergy axis sourceIndex center radius
      hν hE hK hUO hOK hθ hθRange hθOne hg hgPos hWeak hA hRawBudget hLower hRadius hSep
      hWindow hf hLocal hEventuallyInside
  refine ⟨subseq, collision, scaleLimit, centerLimit, hMono, hLimits, hCollisions, hProtected,
    hWindows, hBudget, hFinite, hCard, hHalf, ?_⟩
  intro ell k m hCharge ω hEnergyEq nParts nFaces left right part T₃ T₁ kb kr mb mr
    hLeftNeRight hStokesK hStokesM Δk Δm Δκ Δμ loss aCount oCount
  obtain ⟨hDeltaK, hDeltaM, hEnergySum, hChargeEnergy, hLossFormula, hCount,
      hLossLower, hCardLower, hFintypeCard, hEmpty, hIndex⟩ :=
    hChargeBudget ell k m hCharge hEnergyEq nParts nFaces left right part T₃ T₁ kb kr mb mr
      hLeftNeRight hStokesK hStokesM
  refine ⟨hDeltaK, hDeltaM, hEnergySum, hChargeEnergy, hLossFormula, hCount, hLossLower,
    hCardLower, hFintypeCard, hEmpty, hIndex, ?_⟩
  intro nIn nOut nStationary bodyR bodyIdx incoming chain outgoing stationaryR
    stationaryK stationaryM stationaryIndex discardedMatch hStart hEnd hBody hIncoming
    hOutgoing hStationary matched Ires Iactual hLossIndex
  have hStationaryK : (∑ j : Fin nStationary, stationaryK j) = 0 :=
    Finset.sum_eq_zero fun j _ => (hStationary j).1
  have hStationaryM : (∑ j : Fin nStationary, stationaryM j) = 0 :=
    Finset.sum_eq_zero fun j _ => (hStationary j).2.1
  have hStationaryCancellation :
      (∑ j : Fin nStationary, (stationaryIndex j + discardedMatch j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [(hStationary j).2.2.1, (hStationary j).2.2.2]
    exact neg_add_cancel _
  have hActual : Iactual = Ires := by
    change Ires + (∑ j : Fin nStationary, (stationaryIndex j + discardedMatch j)) = Ires
    rw [hStationaryCancellation, add_zero]
  have hChain :=
    stable_chain_index nIn nOut bodyR bodyIdx incoming chain outgoing hStart hEnd hBody
      hIncoming (fun j => (hOutgoing j).1)
  have hFloor : 1 ≤ Ires := hChain.1
  have hNoBubbles : IsEmpty J := (hIndex 1 Iactual hLossIndex).2 (by omega)
  let _ : IsEmpty J := hNoBubbles
  have hKZero : Δk = 0 := hDeltaK.trans (by simp)
  have hMZero : Δm = 0 := hDeltaM.trans (by simp)
  have hLossZero : loss = 0 := hLossFormula.trans (by
    exact_mod_cast (show 8 * Δk + 4 * Δm = (0 : ℤ) by omega))
  have hIndexZero : 1 - Iactual = 0 := by exact_mod_cast hLossIndex.trans hLossZero
  have hOne : Ires = 1 := by omega
  exact ⟨hStationaryK, hStationaryM, hActual, hFloor, hNoBubbles,
    hKZero, hMZero, hLossZero, hOne, hChain.2 hOne⟩

end KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsClassifyTheirActualTotalOneStableChain
