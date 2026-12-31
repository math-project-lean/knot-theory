import KnotHolonomy.ProofExecution20261113.OriginalPuncturedMaximalDeckAtlasEventuallyCapturesItsActualCandidates.CaptureSupport

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology Classical BigOperators ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
namespace KnotHolonomy.ProofExecution20261113.OriginalPuncturedMaximalDeckAtlasEventuallyCapturesItsActualCandidates
universe v
open _root_.KnotHolonomy.FullContracts20261013
open _root_.KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity the_actual_native_curvature_cutoff_keeps_its_own_energy)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowDeckOrbitsHaveTheirActualPhysicalSectorMass (NativeAction)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum.PunctureSupport
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedMaximalDeckAtlasEventuallyCapturesItsActualCandidates.CaptureSupport
open private spatialRotationIso finiteDeckCircle from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions


/-- Canonical chart and density on a fixed matched native lift pair, after
a further cofinal choice. Thus both channels use the identical original
source index, inclusive of the intermediate maximum and candidate subsequences. -/
def ActualFixedNativeAffineRead
    (L : ℕ) (oldCenter : Fin L → ℕ → E4) (oldRadius : Fin L → ℕ → ℝ)
    (newCenter : ℕ → E4) (newRadius : ℕ → ℝ)
    (U : Set E4) (stageRaw stageCutoff : ℕ → E4 → ℝ) (C : ℝ) : Prop :=
    ∃ (i : Fin L) (τ : ℕ → ℕ) (z₀ : E4) (r₀ : ℝ),
      let z := fun n => (oldRadius i (τ n))⁻¹ • (newCenter (τ n) - oldCenter i (τ n))
      let r := fun n => newRadius (τ n) / oldRadius i (τ n)
      let ψ₀ := fun n (x : E4) => oldCenter i (τ n) + oldRadius i (τ n) • x
      let ψ₁ := fun n (x : E4) => newCenter (τ n) + newRadius (τ n) • x
      let q₀ := fun n x => (oldRadius i (τ n))^4 * stageCutoff (τ n) (ψ₀ n x)
      let q₁ := fun n x => (newRadius (τ n))^4 * stageCutoff (τ n) (ψ₁ n x)
      StrictMono τ ∧ (0 < r₀ ∧ 1/C ≤ r₀ ∧ r₀ ≤ C ∧ ‖z₀‖ ≤ C) ∧
      Tendsto z atTop (𝓝 z₀) ∧ Tendsto r atTop (𝓝 r₀) ∧
      (∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
        dist (z n + r n • x) (z₀ + r₀ • x) < ε) ∧
      (∀ n x, ψ₁ n x = ψ₀ n (z n + r n • x) ∧ q₁ n x = (r n)^4 * q₀ n (z n + r n • x)) ∧
      (∀ R : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
        ψ₁ n x ∈ U ∧ ψ₀ n (z n + r n • x) ∈ U ∧
        (newRadius (τ n))^4 * stageRaw (τ n) (ψ₁ n x) =
          (r n)^4 * ((oldRadius i (τ n))^4 * stageRaw (τ n) (ψ₀ n (z n + r n • x))))

/-- Exact open candidate quantifier, applied to the fixed returned original
cover. No separate selected subsequence or different raw source is admitted. -/
def EveryFurtherOriginalCandidateHasCommonCapture
    (ν L : ℕ) (x₀ : E4) (U : Set E4) (raw density : ℕ → E4 → ℝ) (sourceIndex σ : ℕ → ℕ)
    (upCenter : Fin L → ℕ → E4) (upRadius : Fin L → ℕ → ℝ) : Prop :=
    ∀ (ρ : ℕ → ℕ), StrictMono ρ →
      ∀ (eNew : ℝ) (aNew : Bool) (cNew : ℕ → E4) (rNew : ℕ → ℝ) (badNew : Finset E4)
        (V : ℕ) (newPhysical : Fin V → Fin 1) (newRep : Fin 1 → Fin V)
        (newUpCenter : Fin V → ℕ → E4) (newUpRadius : Fin V → ℕ → ℝ)
        (newDeckIndex : DeckGroup ν → Fin V ≃ Fin V),
      NativePuncturedAtlasFamily.{v} density sourceIndex 1 (σ ∘ ρ)
        (fun _ => eNew) (fun _ => aNew) (fun _ => cNew) (fun _ => rNew) (fun _ => badNew) →
      FixedActualPuncturedOrbitLiftRows ν x₀ 1 V (fun _ => aNew) (fun _ => cNew) (fun _ => rNew)
        newPhysical newRep newUpCenter newUpRadius newDeckIndex →
      ∃ C : ℝ, 0 < C ∧
        (∀ᶠ n in atTop, ∀ j, ∃ i, ActualNativeComparability C
          (upCenter i (ρ n)) (newUpCenter j n) (upRadius i (ρ n)) (newUpRadius j n)) ∧
        ∀ j, ActualFixedNativeAffineRead L (fun i => upCenter i ∘ ρ) (fun i => upRadius i ∘ ρ)
          (newUpCenter j) (newUpRadius j) U
          (fun n => raw (sourceIndex (σ (ρ n)))) (fun n => density (sourceIndex (σ (ρ n)))) C

/-- The entire B2795 sharp-window payload with its native deck lift data
fixed as explicit inputs, so the subsequent capture cannot choose another
lift cover. The original (strict) window and source-stage are unchanged. -/
def OriginalSharpRowsOnThisFixedNativeLift
    (ν : ℕ) [NeZero ν] (E : ℝ) (U : Set E4) (raw density : ℕ → E4 → ℝ)
    (sourceIndex σ : ℕ → ℕ) (N L : ℕ)
    (roundEnergy : Fin N → ℝ) (axis : Fin N → Bool)
    (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ) (bad : Fin N → Finset E4)
    (physical : Fin L → Fin N) (rep : Fin N → Fin L)
    (upCenter : Fin L → ℕ → E4) (upRadius : Fin L → ℕ → ℝ)
    (deckIndex : DeckGroup ν → Fin L ≃ Fin L) : Prop :=
  ∃ (fEnergy : Fin N → E4 → ℝ) (qOriginal : Fin N → ℕ → E4 → ℝ),
    (∀ i, NativeRoundPuncturedRead.{v} density sourceIndex σ (center i) (radius i)
      (roundEnergy i) (bad i) (fEnergy i) (qOriginal i)) ∧
    let G : NativeAction ν := fun γ => spatialRotationIso (finiteDeckCircle ν γ)
    ∃ (move : Fin L → DeckGroup ν),
      (∀ j, deckIndex (move j) (rep (physical j)) = j) ∧
      let originalStage := sourceIndex ∘ σ
      let sheetChart := fun j n (x : E4) => upCenter j n + upRadius j n • x
      let sheetQ := fun j n x => (upRadius j n)^4 * density (originalStage n) (sheetChart j n x)
      let sheetF := fun j x => fEnergy (physical j) ((G (move j)).symm x)
      let sheetBad := fun j => (bad (physical j)).image (G (move j))
      let mixed := ∑ i : Fin N, if axis i then roundEnergy i / (ν : ℝ) else roundEnergy i
      (∀ j, OffFiniteNativeMassConvergence (sheetBad j) (sheetQ j) (sheetF j)) ∧
      (∀ j, (∫ x, sheetF j x) = roundEnergy (physical j)) ∧
      (∑ j : Fin L, roundEnergy (physical j)) = (ν : ℝ) * mixed ∧
      (∑ j : Fin L, roundEnergy (physical j)) ≤ E ∧
      mixed ≤ E / (ν : ℝ) ∧
      (N : ℝ) ≤ E / (4 * Real.pi ^ 2) ∧
      ∃ (τ : ℕ → ℕ) (collision : Fin L → Fin L → Option E4),
        StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
        ∀ ε : ℝ, 0 < ε → ∃ (R δ : Fin L → ℝ),
          let P := fun j => (Finset.univ : Finset (Fin L)).image
            (fun k => (collision j k).getD 0) ∪ sheetBad j
          let W := fun j => Metric.closedBall (0 : E4) (R j) \ ⋃ z ∈ P j, Metric.ball z (δ j)
          (∀ j, 1 < R j ∧ 0 < δ j ∧ IsCompact (W j) ∧ MeasurableSet (W j) ∧
            Disjoint (W j) (sheetBad j : Set E4) ∧
            roundEnergy (physical j) - ε < ∫ x in W j, sheetF j x) ∧
          (∀ j, Tendsto (fun n => ∫ x in W j, sheetQ j (τ n) x)
            atTop (𝓝 (∫ x in W j, sheetF j x))) ∧
          ∀ᶠ n in atTop,
            (∀ j, let K := sheetChart j (τ n) '' W j
              MeasurableSet K ∧ K ⊆ U ∧
              (volume : Measure E4).withDensity (ENNReal.ofReal ∘ raw (originalStage (τ n))) K =
                (volume : Measure E4).withDensity (ENNReal.ofReal ∘ density (originalStage (τ n))) K ∧
              (∫ x in K, raw (originalStage (τ n)) x) =
                (∫ x in K, density (originalStage (τ n)) x) ∧
              roundEnergy (physical j) - ε ≤ ∫ x in K, raw (originalStage (τ n)) x) ∧
            (∀ j k, j ≠ k → Disjoint (sheetChart j (τ n) '' W j) (sheetChart k (τ n) '' W k))


def ExpectedWholeB2800 : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (E : ℝ) (x₀ : E4) (K₀ O U : Set E4)
    (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (sourceIndex : ℕ → ℕ),
    let raw := fun n => nativeObservedEnergyDensity g (A n) (J n)
    let density := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
    let D := fun (k : ℤ) (x : E4) => x₀ + integerDeck ν k (x-x₀)
    let Rot := fun k => (integerRotationEntry ν k : Matrix (Fin 4) (Fin 4) ℝ)
    0 < ν → 0 ≤ E → IsCompact K₀ → IsOpen O → IsOpen U → x₀ ∈ U → U ⊆ O → O ⊆ K₀ →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
    (∀ x ∈ K₀, (g x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    (∀ k x, x ∈ U ∩ D k ⁻¹' U → ∀ i j : Fin 4,
      g (D k x) i j = ∑ p : Fin 4, ∑ q : Fin 4, Rot k i p * g x p q * Rot k j q) →
    (∀ n (k : ℤ) i, A n i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
      ∑ j : Fin 4, Rot k j i • actualAd (integerLift ν ell k)⁻¹ (A n j (D k x))) →
    (∀ n, (∫ x in K₀, raw n x) ≤ E) →
    ∃ (N : ℕ) (σ : ℕ → ℕ) (roundEnergy : Fin N → ℝ) (axis : Fin N → Bool)
      (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ) (bad : Fin N → Finset E4)
      (L : ℕ) (physical : Fin L → Fin N) (rep : Fin N → Fin L)
      (upCenter : Fin L → ℕ → E4) (upRadius : Fin L → ℕ → ℝ)
      (deckIndex : DeckGroup ν → Fin L ≃ Fin L),
      NativePuncturedAtlasFamily.{v} density sourceIndex N σ roundEnergy axis center radius bad ∧
      FixedActualPuncturedOrbitLiftRows ν x₀ N L axis center radius physical rep upCenter upRadius deckIndex ∧
      OriginalSharpRowsOnThisFixedNativeLift.{v} ν E U raw density sourceIndex σ N L
        roundEnergy axis center radius bad physical rep upCenter upRadius deckIndex ∧
      (∀ (M : ℕ) (τ : ℕ → ℕ) (otherEnergy : Fin M → ℝ) (otherAxis : Fin M → Bool)
        (otherCenter : Fin M → ℕ → E4) (otherRadius : Fin M → ℕ → ℝ) (otherBad : Fin M → Finset E4),
        NativePuncturedAtlasFamily.{v} density sourceIndex M τ otherEnergy otherAxis otherCenter otherRadius otherBad →
        ActualPuncturedAtlasOrbits ν x₀ M otherAxis otherCenter otherRadius → M ≤ N) ∧
      EveryFurtherOriginalCandidateHasCommonCapture.{v} ν L x₀ U raw density sourceIndex σ upCenter upRadius

/-- Absence of the simultaneous escape is proved by appending the entire
new native deck orbit to the same punctured atlas on a common subsequence. -/
private theorem no_simultaneous_escape_for_a_true_candidate_of_the_original_punctured_maximum
    (ν N L V : ℕ) (x₀ : E4) (density : ℕ → E4 → ℝ) (sourceIndex σ ρ : ℕ → ℕ)
    (energy : Fin N → ℝ) (axis : Fin N → Bool)
    (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ) (bad : Fin N → Finset E4)
    (physical : Fin L → Fin N) (rep : Fin N → Fin L)
    (upCenter : Fin L → ℕ → E4) (upRadius : Fin L → ℕ → ℝ)
    (deckIndex : DeckGroup ν → Fin L ≃ Fin L)
    (eNew : ℝ) (aNew : Bool) (cNew : ℕ → E4) (rNew : ℕ → ℝ) (badNew : Finset E4)
    (newPhysical : Fin V → Fin 1) (newRep : Fin 1 → Fin V)
    (newUpCenter : Fin V → ℕ → E4) (newUpRadius : Fin V → ℕ → ℝ)
    (newDeckIndex : DeckGroup ν → Fin V ≃ Fin V)
    (hOld : NativePuncturedAtlasFamily.{v} density sourceIndex N σ energy axis center radius bad)
    (hOldRows : FixedActualPuncturedOrbitLiftRows ν x₀ N L axis center radius
      physical rep upCenter upRadius deckIndex)
    (hρ : StrictMono ρ)
    (hNew : NativePuncturedAtlasFamily.{v} density sourceIndex 1 (σ ∘ ρ)
      (fun _ => eNew) (fun _ => aNew) (fun _ => cNew) (fun _ => rNew) (fun _ => badNew))
    (hNewRows : FixedActualPuncturedOrbitLiftRows ν x₀ 1 V (fun _ => aNew) (fun _ => cNew)
      (fun _ => rNew) newPhysical newRep newUpCenter newUpRadius newDeckIndex)
    (hMax : ∀ (M : ℕ) (η : ℕ → ℕ) (e : Fin M → ℝ) (a : Fin M → Bool)
        (c : Fin M → ℕ → E4) (r : Fin M → ℕ → ℝ) (b : Fin M → Finset E4),
        NativePuncturedAtlasFamily.{v} density sourceIndex M η e a c r b →
        ActualPuncturedAtlasOrbits ν x₀ M a c r → M ≤ N) :
    ∀ τ : ℕ → ℕ, StrictMono τ →
      (∀ i j, Tendsto (fun n => symmetricNativeScore (upCenter i (ρ (τ n))) (newUpCenter j (τ n))
        (upRadius i (ρ (τ n))) (newUpRadius j (τ n))) atTop atTop) → False := by
  classical
  intro τ hτ hFar
  let ρτ := ρ ∘ τ
  have hρτ : StrictMono ρτ := hρ.comp hτ
  obtain ⟨hσ,hEnergy,hRadius,hSeparated,hProfiles⟩ := hOld
  obtain ⟨_,hNewEnergy,hNewRadius,_,hNewProfiles⟩ := hNew
  let axisPlus : Fin (N+1) → Bool := Fin.lastCases aNew axis
  let energyPlus : Fin (N+1) → ℝ := Fin.lastCases eNew energy
  let centerPlus : Fin (N+1) → ℕ → E4 := Fin.lastCases (cNew ∘ τ) (fun i => center i ∘ ρτ)
  let radiusPlus : Fin (N+1) → ℕ → ℝ := Fin.lastCases (rNew ∘ τ) (fun i => radius i ∘ ρτ)
  let badPlus : Fin (N+1) → Finset E4 := Fin.lastCases badNew bad
  have hOld' := fixed_actual_orbits_retain_all_deck_and_fibre_rows_on_the_same_subsequence
    ν N L x₀ axis center radius physical rep upCenter upRadius deckIndex ρτ hρτ hOldRows
  have hNew' := fixed_actual_orbits_retain_all_deck_and_fibre_rows_on_the_same_subsequence
    ν 1 V x₀ (fun _ => aNew) (fun _ => cNew) (fun _ => rNew)
      newPhysical newRep newUpCenter newUpRadius newDeckIndex τ hτ hNewRows
  have hPosOld (i : Fin L) (n : ℕ) : 0 < upRadius i n := hOldRows.2.2.2.1 i n
  have hPosNew (j : Fin V) (n : ℕ) : 0 < newUpRadius j n := hNewRows.2.2.2.1 j n
  have hCrossOld (i : Fin L) (j : Fin V) : Tendsto
      (fun n => nativeDirectedScore (upCenter i (ρτ n)) (newUpCenter j (τ n))
        (upRadius i (ρτ n)) (newUpRadius j (τ n))) atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [tendsto_atTop.1 (hFar i j) B] with n hn
    exact hn.trans (symmetric_native_score_controls_both_original_directions _ _ _ _
      (hPosOld i (ρτ n)) (hPosNew j (τ n))).1
  have hCrossNew (j : Fin V) (i : Fin L) : Tendsto
      (fun n => nativeDirectedScore (newUpCenter j (τ n)) (upCenter i (ρτ n))
        (newUpRadius j (τ n)) (upRadius i (ρτ n))) atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [tendsto_atTop.1 (hFar i j) B] with n hn
    exact hn.trans (symmetric_native_score_controls_both_original_directions _ _ _ _
      (hPosOld i (ρτ n)) (hPosNew j (τ n))).2
  have hJoinedOrbits : ActualPuncturedAtlasOrbits ν x₀ (N+1) axisPlus centerPlus radiusPlus :=
    old_and_one_separated_actual_orbit_cover_the_native_mixed_sum
      ν N L V x₀ axis (fun i => center i ∘ ρτ) (fun i => radius i ∘ ρτ)
      physical rep (fun i => upCenter i ∘ ρτ) (fun i => upRadius i ∘ ρτ) deckIndex
      aNew (cNew ∘ τ) (rNew ∘ τ) newPhysical newRep
      (fun j => newUpCenter j ∘ τ) (fun j => newUpRadius j ∘ τ) newDeckIndex
      hOld' hNew' hCrossOld hCrossNew
  have hJoined : NativePuncturedAtlasFamily.{v} density sourceIndex (N+1) (σ ∘ ρτ)
      energyPlus axisPlus centerPlus radiusPlus badPlus := by
    refine ⟨hσ.comp hρτ, ?_, ?_, ?_, ?_⟩
    · intro k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simpa only [energyPlus, Fin.lastCases_last] using hNewEnergy (0 : Fin 1)
      · simpa only [energyPlus, Fin.lastCases_castSucc] using hEnergy i
    · intro k n
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simpa only [radiusPlus, Fin.lastCases_last, Function.comp_apply] using hNewRadius (0 : Fin 1) (τ n)
      · simpa only [radiusPlus, Fin.lastCases_castSucc, Function.comp_apply] using hRadius i (ρτ n)
    · obtain ⟨_,_,joinedRep,_,_,_,hRep,hRepRead,_,_,_,hSep,_,_,_,_,_⟩ := hJoinedOrbits
      intro i j hij
      have hne : joinedRep i ≠ joinedRep j := by
        intro h
        apply hij
        rw [← hRep i, ← hRep j, h]
      have hCi (k : ℕ) := (hRepRead i k).1
      have hCj (k : ℕ) := (hRepRead j k).1
      have hRi (k : ℕ) := (hRepRead i k).2
      have hRj (k : ℕ) := (hRepRead j k).2
      simpa only [hCi, hCj, hRi, hRj] using hSep (joinedRep i) (joinedRep j) hne
    · intro k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · obtain ⟨f,q,hRead⟩ := hNewProfiles (0 : Fin 1)
        refine ⟨f,q ∘ τ,?_⟩
        simpa only [energyPlus, centerPlus, radiusPlus, badPlus, Fin.lastCases_last, ρτ, Function.comp_def] using
          original_punctured_native_round_rows_survive_the_same_further_subsequence
           density sourceIndex (σ ∘ ρ) τ cNew rNew eNew badNew f q hτ hRead
      · obtain ⟨f,q,hRead⟩ := hProfiles i
        refine ⟨f,q ∘ ρτ,?_⟩
        simpa only [energyPlus, centerPlus, radiusPlus, badPlus, Fin.lastCases_castSucc] using
          original_punctured_native_round_rows_survive_the_same_further_subsequence
            density sourceIndex σ ρτ (center i) (radius i) (energy i) (bad i) f q hρτ hRead
  exact Nat.not_succ_le_self N
    (hMax (N+1) (σ ∘ ρτ) energyPlus axisPlus centerPlus radiusPlus badPlus hJoined hJoinedOrbits)

private theorem the_actual_shrinking_chart_stays_in_its_original_open_plateau
    (x₀ : E4) (U : Set E4) (hU : IsOpen U) (hIn : x₀ ∈ U)
    (c : ℕ → E4) (r : ℕ → ℝ)
    (hc : Tendsto c atTop (𝓝 x₀)) (hr : Tendsto r atTop (𝓝 0)) :
    ∀ R : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R, c n + r n • x ∈ U := by
  obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.1 hU x₀ hIn
  intro R
  let H := max 1 R
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [(Metric.tendsto_nhds.1 hc) (δ/2) (half_pos hδ),
    (Metric.tendsto_nhds.1 hr) ((δ/2)/H) (div_pos (half_pos hδ) hH)] with n hcn hrn
  intro x hx
  have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hc' : ‖c n-x₀‖ < δ/2 := by simpa only [dist_eq_norm] using hcn
  have hr' : ‖r n‖ < (δ/2)/H := by simpa only [dist_zero_right] using hrn
  have hSm : ‖r n‖ * ‖x‖ < δ/2 :=
    (mul_le_mul_of_nonneg_left (hxR.trans (le_max_right _ _)) (norm_nonneg _)).trans_lt
      ((lt_div_iff₀ hH).1 hr')
  apply hBall
  rw [Metric.mem_ball, dist_eq_norm, show c n + r n • x - x₀ = (c n-x₀) + r n • x by abel]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul]
  linarith

private theorem capture_the_actual_positive_candidate_on_each_of_its_original_lifts
    (ν N L : ℕ) [NeZero ν] (x₀ : E4) (U : Set E4) (raw density : ℕ → E4 → ℝ) (sourceIndex σ : ℕ → ℕ)
    (energy : Fin N → ℝ) (axis : Fin N → Bool)
    (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ) (bad : Fin N → Finset E4)
    (physical : Fin L → Fin N) (rep : Fin N → Fin L)
    (upCenter : Fin L → ℕ → E4) (upRadius : Fin L → ℕ → ℝ)
    (deckIndex : DeckGroup ν → Fin L ≃ Fin L)
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hAgree : ∀ n, EqOn (density n) (raw n) U)
    (hOld : NativePuncturedAtlasFamily.{v} density sourceIndex N σ energy axis center radius bad)
    (hRows : FixedActualPuncturedOrbitLiftRows ν x₀ N L axis center radius
      physical rep upCenter upRadius deckIndex)
    (hMax : ∀ (M : ℕ) (η : ℕ → ℕ) (e : Fin M → ℝ) (a : Fin M → Bool)
        (c : Fin M → ℕ → E4) (r : Fin M → ℕ → ℝ) (b : Fin M → Finset E4),
        NativePuncturedAtlasFamily.{v} density sourceIndex M η e a c r b →
        ActualPuncturedAtlasOrbits ν x₀ M a c r → M ≤ N) :
    EveryFurtherOriginalCandidateHasCommonCapture.{v} ν L x₀ U raw density sourceIndex σ upCenter upRadius := by
  classical
  intro ρ hρ eNew aNew cNew rNew badNew V newPhysical newRep newUpCenter newUpRadius newDeckIndex
    hNew hNewRows
  have hSaved := hRows
  have hNewSaved := hNewRows
  obtain ⟨_,_,_,hPosOld,hLimOld,_,_,_,_,hDeckOld,_⟩ := hSaved
  obtain ⟨_,_,_,hPosNew,hLimNew,_,_,_,hTransitNew,hDeckNew,_⟩ := hNewSaved
  let score := fun (i : Fin L) (j : Fin V) (n : ℕ) =>
    symmetricNativeScore (upCenter i (ρ n)) (newUpCenter j n) (upRadius i (ρ n)) (newUpRadius j n)
  have hDeck (γ : DeckGroup ν) (i : Fin L) (j : Fin V) (n : ℕ) :
      score (deckIndex γ i) (newDeckIndex γ j) n = score i j n := by
    let G := spatialRotationIso (finiteDeckCircle ν γ)
    obtain ⟨_,hRO,hCO⟩ := hDeckOld γ i (ρ n)
    obtain ⟨_,hRN,hCN⟩ := hDeckNew γ j n
    change symmetricNativeScore _ _ _ _ = symmetricNativeScore _ _ _ _
    rw [hRO,hCO,hRN,hCN]
    change upRadius i (ρ n) / newUpRadius j n + newUpRadius j n / upRadius i (ρ n) +
        dist (G (upCenter i (ρ n))) (G (newUpCenter j n)) / (upRadius i (ρ n) + newUpRadius j n) = _
    rw [G.isometry.dist_eq]
    rfl
  have hTrans (j j' : Fin V) : ∃ γ, newDeckIndex γ j = j' :=
    hTransitNew j j' (Subsingleton.elim _ _)
  have hNo := no_simultaneous_escape_for_a_true_candidate_of_the_original_punctured_maximum
    ν N L V x₀ density sourceIndex σ ρ energy axis center radius bad physical rep upCenter upRadius deckIndex
    eNew aNew cNew rNew badNew newPhysical newRep newUpCenter newUpRadius newDeckIndex hOld hRows hρ hNew
    hNewRows hMax
  obtain ⟨C, hC, hT⟩ := if_no_separated_actual_extension_then_one_eventual_score_bound
    deckIndex newDeckIndex score hDeck hTrans hNo
  let B := max C (C*(C+1))
  have hB : 0 < B := hC.trans_le (le_max_left _ _)
  have hBound : ∀ᶠ n in atTop, ∀ j, ∃ i, ActualNativeComparability B (upCenter i (ρ n))
      (newUpCenter j n) (upRadius i (ρ n)) (newUpRadius j n) := by
    filter_upwards [hT] with n hn
    intro j
    obtain ⟨i,hi⟩ := hn j
    exact ⟨i, bounded_symmetric_score_gives_actual_native_comparability C
      (upRadius i (ρ n)) (newUpRadius j n) (upCenter i (ρ n)) (newUpCenter j n)
      hC (hPosOld i (ρ n)) (hPosNew j n) hi⟩
  refine ⟨B,hB,hBound,?_⟩
  intro j
  obtain ⟨i,τ,z₀,r₀,hτ,hPositive,hz,hr,hUniform,hQuartic⟩ :=
    comparable_native_lifts_yield_a_fixed_nonzero_affine_limit_and_exact_quartic_read
      L (fun i => upCenter i ∘ ρ) (fun i => upRadius i ∘ ρ) (newUpCenter j) (newUpRadius j)
      (fun n => density (sourceIndex (σ (ρ n)))) (fun i n => hPosOld i (ρ n))
      (hPosNew j) B hB (hBound.mono fun n hn => hn j)
  refine ⟨i,τ,z₀,r₀,hτ,hPositive,hz,hr,hUniform,hQuartic,?_⟩
  intro R
  have hLocal := the_actual_shrinking_chart_stays_in_its_original_open_plateau x₀ U hU hx₀
    (newUpCenter j ∘ τ) (newUpRadius j ∘ τ)
    ((hLimNew j).1.comp hτ.tendsto_atTop) ((hLimNew j).2.comp hτ.tendsto_atTop) R
  filter_upwards [hLocal] with n hn
  intro x hx
  let z := (upRadius i (ρ (τ n)))⁻¹ • (newUpCenter j (τ n) - upCenter i (ρ (τ n)))
  let rel := newUpRadius j (τ n) / upRadius i (ρ (τ n))
  let oldPoint := upCenter i (ρ (τ n)) + upRadius i (ρ (τ n)) • (z+rel • x)
  let newPoint := newUpCenter j (τ n) + newUpRadius j (τ n) • x
  have hNewIn : newPoint ∈ U := hn x hx
  have hEq : newPoint = oldPoint := (hQuartic n x).1
  have hOldIn : oldPoint ∈ U := hEq ▸ hNewIn
  refine ⟨hNewIn,hOldIn,?_⟩
  let src := sourceIndex (σ (ρ (τ n)))
  have hc := (hQuartic n x).2
  change (newUpRadius j (τ n))^4 * density src newPoint =
    rel^4 * ((upRadius i (ρ (τ n)))^4 * density src oldPoint) at hc
  rw [hAgree src hNewIn, hAgree src hOldIn] at hc
  exact hc


set_option maxHeartbeats 18000000 in
theorem the_original_punctured_maximal_deck_atlas_eventually_captures_its_actual_candidates :
    ExpectedWholeB2800.{v} := by
  classical
  intro ν ell hνinst E x₀ K₀ O U θ g A J sourceIndex raw density D Rot hν hE hK hO hU hx₀ hUO hOK
    hθ hθRange hθOne hMetric hMetricPos hRows hA hGMetric hGA hBudget
  obtain ⟨N,σ,energy,axis,center,radius,bad,hOld,_hOrbits,hSharp,hMax,_hLegacy⟩ :=
    the_original_punctured_native_atlases_attain_their_actual_sharp_maximum.{v}
      ν ell E x₀ K₀ O U θ g A J sourceIndex hν hE hK hO hU hx₀ hUO hOK
      hθ hθRange hθOne hMetric hMetricPos hRows hA hGMetric hGA hBudget
  obtain ⟨fEnergy,qOriginal,hProfile,L,physical,rep,upCenter,upRadius,deckIndex,
    hPhys,hRep,hCount,hPos,hLim,hSep,hUnit,hMul,hTrans,hDeck,hAxis,hSharpTail⟩ := hSharp
  have hFixed : FixedActualPuncturedOrbitLiftRows ν x₀ N L axis center radius
      physical rep upCenter upRadius deckIndex :=
    ⟨hPhys,hRep,hCount,hPos,hLim,hSep,hUnit,hMul,hTrans,hDeck,hAxis⟩
  have hSharpFixed : OriginalSharpRowsOnThisFixedNativeLift.{v} ν E U raw density sourceIndex σ N L
      energy axis center radius bad physical rep upCenter upRadius deckIndex :=
    ⟨fEnergy,qOriginal,hProfile,hSharpTail⟩
  have hAgree (n : ℕ) : EqOn (density n) (raw n) U :=
    (the_actual_native_curvature_cutoff_keeps_its_own_energy K₀ U θ g (A n) (J n)
      hK (hUO.trans hOK) hθ hθRange hθOne hMetric hMetricPos (hA n) (hRows n).2.1).2.2.2.2.1
  exact ⟨N,σ,energy,axis,center,radius,bad,L,physical,rep,upCenter,upRadius,deckIndex,hOld,hFixed,hSharpFixed,hMax,
    capture_the_actual_positive_candidate_on_each_of_its_original_lifts.{v}
      ν N L x₀ U raw density sourceIndex σ energy axis center radius bad physical rep upCenter upRadius deckIndex
      hU hx₀ hAgree hOld hFixed hMax⟩

end KnotHolonomy.ProofExecution20261113.OriginalPuncturedMaximalDeckAtlasEventuallyCapturesItsActualCandidates
