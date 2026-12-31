import KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects
import KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeAtomicOrbitHasItsActualSectorBudget.FibreSupport
import KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeAtomicOrbitHasItsActualSectorBudget.AtomSupport
import KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowDeckOrbitsHaveTheirActualPhysicalSectorMass
import KnotHolonomy.ProofExecution20261113.OriginalMaximalNativeCyclicAtlasHasItsActualFullLiftEnergy.TransportSupport

noncomputable section
open Set Filter MeasureTheory Manifold Bundle KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology Classical BigOperators ENNReal NNReal Manifold ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000
set_option linter.unusedVariables false
namespace KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeAtomicOrbitHasItsActualSectorBudget
universe v
open _root_.KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity the_actual_native_curvature_cutoff_keeps_its_own_energy)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeDeckEquivarianceCarriesItsActualOrbitMass
  (the_same_actual_native_weak_deck_source_keeps_every_physical_image_mass)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowDeckOrbitsHaveTheirActualPhysicalSectorMass (NativeAction originalDeckRows originalStrictSector)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalMaximalNativeCyclicAtlasHasItsActualFullLiftEnergy.TransportSupport
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum.PunctureSupport
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedMaximalDeckAtlasEventuallyCapturesItsActualCandidates
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedMaximalDeckAtlasEventuallyCapturesItsActualCandidates.CaptureSupport
open _root_.KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport
open private spatialRotationIso finiteDeckCircle from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.CapturedSupport

open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.JointSupport
open KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry (S4 chartZero)
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume


open _root_.KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeAtomicOrbitHasItsActualSectorBudget.FibreSupport
open _root_.KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeAtomicOrbitHasItsActualSectorBudget.AtomSupport
open private original_action_one original_action_mul sector_mass_on_same_saturated_set
  native_strict_sector_measurable from
  KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowDeckOrbitsHaveTheirActualPhysicalSectorMass
open private finiteDeckCircle_intCast from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
open private affine_actual_closedBall_image from
  KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.CapturedSupport

/-- Exact same finite positive-atom orbit, with a single original weak-pair
selection and the original raw energy on a saturated physical plateau packet. -/
def NativeSaturatedAtomOrbitBudget
    (ν V' : ℕ) [NeZero ν] (E : ℝ) (x₀ : E4)
    (G : NativeAction ν) (U : Set E4) (raw : ℕ → E4 → ℝ)
    (c : Fin V' → ℕ → E4) (s : ℕ → ℝ) (j₀ : Fin V')
    (move : Fin V' → DeckGroup ν) (deck : DeckGroup ν → Fin V' ≃ Fin V')
    (T₀ : E4 → E4) (L₀ L₁ : FiniteMeasure E4) (κ : ℕ → ℕ) : Prop :=
  ∃ P : Finset E4,
    (∀ p : E4, p ∈ P ↔ 0 < (L₁ : Measure E4) {p}) ∧
    (∀ γ : DeckGroup ν, deck γ j₀ = j₀ → G γ '' (P : Set E4) = P) ∧
    (∀ p, p ∈ P → (L₁ : Measure E4) {p} = (L₀ : Measure E4) {T₀ p}) ∧
    ∃ (ι : ℕ → ℕ) (d : ℕ → ℝ),
      let a := κ ∘ ι
      let packet := fun n (j : Fin V') =>
        ⋃ p ∈ P, Metric.closedBall (c j (a n) + s (a n) • G (move j) p) (s (a n) * d n)
      let basePacket := fun n =>
        ⋃ p ∈ P, Metric.closedBall (c j₀ (a n) + s (a n) • p) (s (a n) * d n)
      let Q := fun n => ⋃ γ : DeckGroup ν, G γ '' basePacket n
      let S := originalStrictSector ν G
      let total := ∑ p ∈ P, ((L₁ : Measure E4) {p}).toReal
      let totalOld := ∑ p ∈ P, ((L₀ : Measure E4) {T₀ p}).toReal
      StrictMono ι ∧ Tendsto d atTop (𝓝 0) ∧
      Tendsto (fun n => s (a n) * d n) atTop (𝓝 0) ∧
      (∀ n, 0 < d n ∧ d n ≤ 1) ∧
      (∀ n j, packet n j = G (move j) '' basePacket n) ∧
      (∀ n, Q n = ⋃ j, packet n j) ∧
      (∀ n γ x, G γ x ∈ Q n ↔ x ∈ Q n) ∧
      (∀ᶠ n in atTop, Q n ⊆ U ∧ Pairwise (fun i j : Fin V' => Disjoint (packet n i) (packet n j))) ∧
      (∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, Q n ⊆ Metric.ball x₀ R) ∧
      (∀ n j, MeasurableSet (packet n j)) ∧
      (∀ᶠ n in atTop, ∀ j, (∫ y in packet n j, raw (a n) y) = ∫ y in basePacket n, raw (a n) y) ∧
      Tendsto (fun n => ∫ y in basePacket n, raw (a n) y) atTop (𝓝 total) ∧
      Tendsto (fun n => ∫ y in Q n, raw (a n) y) atTop (𝓝 ((V' : ℝ) * total)) ∧
      Tendsto (fun n => ∫ y in S ∩ Q n, raw (a n) y) atTop (𝓝 ((V' : ℝ) / (ν : ℝ) * total)) ∧
      totalOld = total ∧ (V' : ℝ) * total ≤ E ∧
      (V' : ℝ) / (ν : ℝ) * total ≤ E / (ν : ℝ)

/-- The old and new measures and their real sector-window receiver are placed
under ONE existential scaling/sheaf read. The receiver cannot choose another
weak limit, another cutoff, or another captured representative. -/
def SameOriginalB2809PacketWithItsNativeSectorBudget
    (ν V' : ℕ) [NeZero ν] (E : ℝ) (x₀ : E4)
    (G : NativeAction ν) (U : Set E4) (raw : ℕ → E4 → ℝ)
    (c₀ : ℕ → E4) (c : Fin V' → ℕ → E4) (s₀ s : ℕ → ℝ)
    (j₀ : Fin V') (move : Fin V' → DeckGroup ν) (deck : DeckGroup ν → Fin V' ≃ Fin V')
    (z : ℕ → E4) (r : ℕ → ℝ) (z₀ : E4) (r₀ : ℝ)
    (u w : ℕ → E4 → ℝ) (fOld fNew : E4 → ℝ)
    (oldHoles newHoles : Finset E4) : Prop :=
  let T := fun n (p : E4) => z n + r n • p
  let T₀ := fun (p : E4) => z₀ + r₀ • p
  let diagDensity := fun (f : E4 → ℝ) => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (f x))
  ∃ (m₀ m₁ : ℕ → FiniteMeasure E4) (κ : ℕ → ℕ) (S₀ S₁ : FiniteMeasure S4)
     (L₀ L₁ : FiniteMeasure E4),
    StrictMono κ ∧
    (∀ n, (m₀ n : Measure E4) = diagDensity (u n) ∧ (m₁ n : Measure E4) = diagDensity (w n)) ∧
    (∀ n, (m₀ n).mass = (m₁ n).mass ∧ (m₁ n).mass ≤ Real.toNNReal E) ∧
    Tendsto (fun n => (m₀ (κ n)).map chartZero) atTop (𝓝 S₀) ∧
    Tendsto (fun n => (m₁ (κ n)).map chartZero) atTop (𝓝 S₁) ∧
    S₀.mass = S₁.mass ∧ S₀.mass ≤ Real.toNNReal E ∧
    L₀ = nativeFiniteRead S₀ ∧ L₁ = nativeFiniteRead S₁ ∧
    ((S₀ : Measure S4) univ = (L₀ : Measure E4) univ + (S₀ : Measure S4) {omittedRoundPoint}) ∧
    ((S₁ : Measure S4) univ = (L₁ : Measure E4) univ + (S₁ : Measure S4) {omittedRoundPoint}) ∧
    NativeLocalMassBounds (m₀ ∘ κ) L₀ ∧ NativeLocalMassBounds (m₁ ∘ κ) L₁ ∧
    (L₀ : Measure E4) = diagDensity fOld + Measure.sum
      (fun p : (oldHoles : Set E4) => ((L₀ : Measure E4) {p.1}) • Measure.dirac p.1) ∧
    (L₁ : Measure E4) = diagDensity fNew + Measure.sum
      (fun p : (newHoles : Set E4) => ((L₁ : Measure E4) {p.1}) • Measure.dirac p.1) ∧
    (∀ p : E4, (0 < (L₁ : Measure E4) {p} ↔ 0 < (L₀ : Measure E4) {T₀ p}) ∧
      (L₁ : Measure E4) {p} = (L₀ : Measure E4) {T₀ p} ∧
      (0 < (L₁ : Measure E4) {p} → p ∈ newHoles ∧ T₀ p ∈ oldHoles)) ∧
    (L₁ : Measure E4) = (L₀ : Measure E4).map (fun p => r₀⁻¹ • (p-z₀)) ∧
    NativePhysicalAtomWindows raw U c₀ (c j₀) s₀ s T T₀ m₀ m₁ L₀ L₁ κ ∧
    NativeSaturatedAtomOrbitBudget ν V' E x₀ G U raw c s j₀ move deck T₀ L₀ L₁ κ

def ExpectedWholeB2814OriginalSameAtomicDeckOrbitSectorBudget : Prop :=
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
      (deckIndex : DeckGroup ν → Fin L ≃ Fin L)
      (fOld : Fin N → E4 → ℝ) (qOld : Fin N → ℕ → E4 → ℝ)
      (moveOld : Fin L → DeckGroup ν),
      let G : NativeAction ν := fun γ => spatialRotationIso (finiteDeckCircle ν γ)
      NativePuncturedAtlasFamily.{v} density sourceIndex N σ roundEnergy axis center radius bad ∧
      FixedActualPuncturedOrbitLiftRows ν x₀ N L axis center radius physical rep upCenter upRadius deckIndex ∧
      OriginalSharpRowsOnThisFixedNativeLift.{v} ν E U raw density sourceIndex σ N L
        roundEnergy axis center radius bad physical rep upCenter upRadius deckIndex ∧
      (∀ (M : ℕ) (τ : ℕ → ℕ) (otherEnergy : Fin M → ℝ) (otherAxis : Fin M → Bool)
        (otherCenter : Fin M → ℕ → E4) (otherRadius : Fin M → ℕ → ℝ) (otherBad : Fin M → Finset E4),
        NativePuncturedAtlasFamily.{v} density sourceIndex M τ otherEnergy otherAxis otherCenter otherRadius otherBad →
        ActualPuncturedAtlasOrbits ν x₀ M otherAxis otherCenter otherRadius → M ≤ N) ∧
      EveryFurtherOriginalCandidateHasCommonCapture.{v} ν L x₀ U raw density sourceIndex σ upCenter upRadius ∧
      (∀ i, NativeRoundPuncturedRead.{v} density sourceIndex σ (center i) (radius i)
         (roundEnergy i) (bad i) (fOld i) (qOld i)) ∧
      (∀ i : Fin L, deckIndex (moveOld i) (rep (physical i)) = i) ∧
      ∀ (ρ : ℕ → ℕ), StrictMono ρ →
        ∀ (eNew : ℝ) (aNew : Bool) (cNew : ℕ → E4) (rNew : ℕ → ℝ) (newBad : Finset E4)
          (V' : ℕ) (newPhysical : Fin V' → Fin 1) (newRep : Fin 1 → Fin V')
          (newUpCenter : Fin V' → ℕ → E4) (newUpRadius : Fin V' → ℕ → ℝ)
          (newDeckIndex : DeckGroup ν → Fin V' ≃ Fin V'),
        NativePuncturedAtlasFamily.{v} density sourceIndex 1 (σ ∘ ρ)
          (fun _ => eNew) (fun _ => aNew) (fun _ => cNew) (fun _ => rNew) (fun _ => newBad) →
        FixedActualPuncturedOrbitLiftRows ν x₀ 1 V' (fun _ => aNew) (fun _ => cNew) (fun _ => rNew)
          newPhysical newRep newUpCenter newUpRadius newDeckIndex →
        ∃ (fNew : E4 → ℝ) (qNew : ℕ → E4 → ℝ) (moveNew : Fin V' → DeckGroup ν),
          NativeRoundPuncturedRead.{v} density sourceIndex (σ ∘ ρ) cNew rNew eNew newBad fNew qNew ∧
          (∀ j, newDeckIndex (moveNew j) (newRep (newPhysical j)) = j) ∧
          (∀ j : Fin V', ∃ (i : Fin L) (τ : ℕ → ℕ) (z₀ : E4) (r₀ : ℝ),
            let z := fun n => (upRadius i (ρ (τ n)))⁻¹ •
              (newUpCenter j (τ n) - upCenter i (ρ (τ n)))
            let r := fun n => newUpRadius j (τ n) / upRadius i (ρ (τ n))
            let T := fun n (x : E4) => z n + r n • x
            let T₀ := fun (x : E4) => z₀ + r₀ • x
            let ψ₀ := fun n (x : E4) => upCenter i (ρ (τ n)) + upRadius i (ρ (τ n)) • x
            let ψ₁ := fun n (x : E4) => newUpCenter j (τ n) + newUpRadius j (τ n) • x
            let u := fun n x => (upRadius i (ρ (τ n)))^4 *
              density (sourceIndex (σ (ρ (τ n)))) (ψ₀ n x)
            let w := fun n x => (newUpRadius j (τ n))^4 *
              density (sourceIndex (σ (ρ (τ n)))) (ψ₁ n x)
            let f := fun x => fOld (physical i) ((G (moveOld i)).symm x)
            let gNew := fun x => fNew ((G (moveNew j)).symm x)
            let oldHoles := (bad (physical i)).image (G (moveOld i))
            let newHoles := newBad.image (G (moveNew j))
            StrictMono τ ∧ 0 < r₀ ∧ Tendsto z atTop (𝓝 z₀) ∧ Tendsto r atTop (𝓝 r₀) ∧
            (∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
                dist (T n x) (T₀ x) < ε) ∧
            (∀ n x, ψ₁ n x = ψ₀ n (T n x) ∧ w n x = (r n)^4 * u n (T n x)) ∧
            (∀ R : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
              ψ₁ n x ∈ U ∧ ψ₀ n (T n x) ∈ U ∧
              (newUpRadius j (τ n))^4 * raw (sourceIndex (σ (ρ (τ n)))) (ψ₁ n x) =
                (r n)^4 * ((upRadius i (ρ (τ n)))^4 *
                  raw (sourceIndex (σ (ρ (τ n)))) (ψ₀ n (T n x)))) ∧
            OffFiniteNativeMassConvergence oldHoles u f ∧
            OffFiniteNativeMassConvergence newHoles w gNew ∧
            (∀ K : Set E4, IsCompact K → Disjoint K ((newHoles : Set E4) ∪ T₀ ⁻¹' (oldHoles : Set E4)) →
              (∫ x in K, gNew x) = ∫ y in T₀ '' K, f y) ∧
            gNew =ᵐ[(volume : Measure E4)] (fun x => r₀^4 * f (T₀ x)) ∧
            (∫ x, gNew x ∂(volume : Measure E4)) = (∫ y, f y ∂(volume : Measure E4)) ∧
            eNew = roundEnergy (physical i) ∧
            ActualOriginalCapturedAtomicDefect E (fun n => raw (sourceIndex (σ (ρ (τ n))))) U
              (fun n => upCenter i (ρ (τ n))) (fun n => newUpCenter j (τ n))
              (fun n => upRadius i (ρ (τ n))) (fun n => newUpRadius j (τ n))
              z r z₀ r₀ u w f gNew oldHoles newHoles) ∧
          let j := newRep 0
          ∃ (i : Fin L) (τ : ℕ → ℕ) (z₀ : E4) (r₀ : ℝ)
            (F : Fin V' ≃ {k : Fin L // physical k = physical i}),
            let z := fun n => (upRadius i (ρ (τ n)))⁻¹ •
              (newUpCenter j (τ n) - upCenter i (ρ (τ n)))
            let r := fun n => newUpRadius j (τ n) / upRadius i (ρ (τ n))
            let ψ₀ := fun n (p : E4) => upCenter i (ρ (τ n)) + upRadius i (ρ (τ n)) • p
            let ψ₁ := fun n (p : E4) => newUpCenter j (τ n) + newUpRadius j (τ n) • p
            let stage := fun n => sourceIndex (σ (ρ (τ n)))
            let u := fun n p => (upRadius i (ρ (τ n)))^4 * density (stage n) (ψ₀ n p)
            let w := fun n p => (newUpRadius j (τ n))^4 * density (stage n) (ψ₁ n p)
            let f := fun p => fOld (physical i) ((G (moveOld i)).symm p)
            let gNew := fun p => fNew ((G (moveNew j)).symm p)
            let oldHoles := (bad (physical i)).image (G (moveOld i))
            let newHoles := newBad.image (G (moveNew j))
            StrictMono τ ∧ 0 < r₀ ∧ Tendsto z atTop (𝓝 z₀) ∧ Tendsto r atTop (𝓝 r₀) ∧
            (F j).1 = i ∧
            (∀ k γ, (F (newDeckIndex γ k)).1 = deckIndex γ (F k).1) ∧
            (∀ k, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, ActualNativeComparability C
              (upCenter (F k).1 (ρ (τ n))) (newUpCenter k (τ n))
              (upRadius (F k).1 (ρ (τ n))) (newUpRadius k (τ n))) ∧
            (∀ k h, (∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, ActualNativeComparability C
              (upCenter h (ρ (τ n))) (newUpCenter k (τ n))
              (upRadius h (ρ (τ n))) (newUpRadius k (τ n))) → h = (F k).1) ∧
            V' = (if aNew then 1 else ν) ∧
            V' = (if axis (physical i) then 1 else ν) ∧
            (∀ k, Tendsto (fun n => newUpRadius k (τ n) / upRadius (F k).1 (ρ (τ n))) atTop (𝓝 r₀) ∧
              Tendsto (fun n => (upRadius (F k).1 (ρ (τ n)))⁻¹ •
                (newUpCenter k (τ n)-upCenter (F k).1 (ρ (τ n)))) atTop (𝓝 (G (moveNew k) z₀))) ∧
            eNew = roundEnergy (physical i) ∧
            SameOriginalB2809PacketWithItsNativeSectorBudget ν V' E x₀ G U
              (raw ∘ stage) (upCenter i ∘ ρ ∘ τ) (fun k => newUpCenter k ∘ τ)
              (upRadius i ∘ ρ ∘ τ) (newUpRadius j ∘ τ) j moveNew newDeckIndex
              z r z₀ r₀ u w f gNew oldHoles newHoles


/-- Identify the union of all actual deck translates with one translate per
original sheet; stabilizers do not get counted as extra sheets. -/
theorem the_original_stabilizer_packet_uses_each_actual_sheet_exactly_once
    (ν V : ℕ) [NeZero ν] (G : NativeAction ν) (hG : originalDeckRows ν G)
    (deck : DeckGroup ν → Fin V ≃ Fin V)
    (hOne : ∀ j, deck 1 j = j)
    (hMul : ∀ γ δ j, deck (γ*δ) j = deck γ (deck δ j))
    (j₀ : Fin V) (move : Fin V → DeckGroup ν)
    (hMove : ∀ j, deck (move j) j₀ = j)
    (A : Set E4)
    (hStable : ∀ γ, deck γ j₀ = j₀ → G γ '' A = A) :
    let Q := ⋃ γ : DeckGroup ν, G γ '' A
    Q = ⋃ j : Fin V, G (move j) '' A ∧ (∀ γ x, G γ x ∈ Q ↔ x ∈ Q) := by
  intro Q
  have hGM := original_action_mul ν G hG
  have hG1 := original_action_one ν G hG
  have hCompose (γ δ : DeckGroup ν) (B : Set E4) :
      G γ '' (G δ '' B) = G (γ*δ) '' B := by
    rw [Set.image_image]
    exact congrArg (fun f : E4 → E4 => f '' B)
      (funext fun x => (hGM γ δ x).symm)
  have hRepr (γ : DeckGroup ν) :
      G γ '' A = G (move (deck γ j₀)) '' A := by
    let δ := move (deck γ j₀)
    let η := δ⁻¹*γ
    have hδ : deck δ j₀ = deck γ j₀ := hMove _
    have hη : deck η j₀ = j₀ := by
      dsimp only [η]
      rw [hMul,← hδ,← hMul,inv_mul_cancel,hOne]
    have hδη : δ*η = γ := by simp [η, ← mul_assoc]
    calc
      G γ '' A = G (δ*η) '' A := congrArg (fun ζ : DeckGroup ν => G ζ '' A) hδη.symm
      _ = G δ '' (G η '' A) := (hCompose δ η A).symm
      _ = G δ '' A := by rw [hStable η hη]
      _ = G (move (deck γ j₀)) '' A := rfl
  constructor
  · ext x
    change (x ∈ ⋃ γ : DeckGroup ν, G γ '' A) ↔ x ∈ ⋃ j : Fin V, G (move j) '' A
    constructor
    · intro hx
      obtain ⟨γ,hγ⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨deck γ j₀, (hRepr γ) ▸ hγ⟩
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨move j,hj⟩
  · intro γ x
    change (G γ x ∈ ⋃ δ : DeckGroup ν, G δ '' A) ↔ x ∈ ⋃ δ : DeckGroup ν, G δ '' A
    constructor
    · intro hx
      obtain ⟨δ,y,hy,hxy⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨γ⁻¹*δ,y,hy,?_⟩
      rw [hGM,hxy,← hGM,inv_mul_cancel,hG1]
    · intro hx
      obtain ⟨δ,y,hy,rfl⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨γ*δ,y,hy,hGM _ _ _⟩


/-- Assemble from the exact original B2809 weak packet. The side conditions are
its native plateau and the same B1966/B-native-deck observations, not new Raw inputs. -/
private theorem the_actual_native_weak_atom_packet_has_its_saturated_real_sector_energy
    (ν V' : ℕ) [NeZero ν] (hν : 0 < ν) (E : ℝ) (x₀ : E4)
    (G : NativeAction ν) (hG : originalDeckRows ν G)
    (hGfix : ∀ γ, G γ x₀ = x₀)
    (K₀ U : Set E4) (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hUK : U ⊆ K₀)
    (raw cutoff : ℕ → E4 → ℝ)
    (hRawInt : ∀ n, IntegrableOn (raw n) K₀ (volume : Measure E4))
    (hInt : ∀ n, Integrable (cutoff n) (volume : Measure E4))
    (hNon : ∀ n x, 0 ≤ cutoff n x)
    (hRawEq : ∀ n, EqOn (cutoff n) (raw n) U)
    (hCutBudget : ∀ n, (∫ y, cutoff n y) ≤ E)
    (hDeckAE : ∀ n γ, (fun x => cutoff n (G γ x)) =ᵐ[
      (volume : Measure E4).restrict (U ∩ (G γ) ⁻¹' U)] cutoff n)
    (hDeckIntegral : ∀ n γ (B : Set E4), MeasurableSet B → B ⊆ U → (G γ '' B) ⊆ U →
      (∫ x in G γ '' B, cutoff n x) = (∫ x in B, cutoff n x))
    (c₀ : ℕ → E4) (s₀ : ℕ → ℝ)
    (c : Fin V' → ℕ → E4) (s : ℕ → ℝ) (j₀ : Fin V')
    (move : Fin V' → DeckGroup ν) (deck : DeckGroup ν → Fin V' ≃ Fin V')
    (hOne : ∀ j, deck 1 j = j)
    (hMul : ∀ γ δ j, deck (γ*δ) j = deck γ (deck δ j))
    (hMove : ∀ j, deck (move j) j₀ = j)
    (hCenter : ∀ γ j n, c (deck γ j) n = G γ (c j n))
    (hcT : Tendsto (c j₀) atTop (𝓝 x₀))
    (hsT : Tendsto s atTop (𝓝 0))
    (hs : ∀ n, 0 < s n)
    (hSep : ∀ i j, i ≠ j → Tendsto
      (fun n => s n/s n + s n/s n + dist (c i n) (c j n)/s n) atTop atTop)
    (hPl : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ q ∈ Metric.closedBall (0 : E4) R,
      c j₀ n+s n • q ∈ U)
    (T : ℕ → E4 → E4) (T₀ : E4 → E4)
    (m₀ m₁ : ℕ → FiniteMeasure E4) (L₀ L₁ : FiniteMeasure E4)
    (κ : ℕ → ℕ) (hκ : StrictMono κ)
    (newHoles : Finset E4)
    (hM₁ : ∀ n, (m₁ n : Measure E4) =
      (volume : Measure E4).withDensity
        (fun q => ENNReal.ofReal ((s n)^4 * cutoff n (c j₀ n+s n • q))))
    (hBounds : NativeLocalMassBounds (m₁ ∘ κ) L₁)
    (hAtomSame : ∀ p : E4, (L₁ : Measure E4) {p} = (L₀ : Measure E4) {T₀ p})
    (hAtomIn : ∀ p : E4, 0 < (L₁ : Measure E4) {p} → p ∈ newHoles)
    (hWindows : NativePhysicalAtomWindows raw U c₀ (c j₀) s₀ s T T₀ m₀ m₁ L₀ L₁ κ) :
    NativeSaturatedAtomOrbitBudget ν V' E x₀ G U raw c s j₀ move deck T₀ L₀ L₁ κ := by
  classical
  let μ : Measure E4 := volume
  have hG1 := original_action_one ν G hG
  have hGM := original_action_mul ν G hG
  have hInv (γ : DeckGroup ν) (p : E4) : G γ⁻¹ (G γ p) = p := by
    rw [← hGM,inv_mul_cancel,hG1]
  have hInv' (γ : DeckGroup ν) (p : E4) : G γ (G γ⁻¹ p) = p := by
    rw [← hGM,mul_inv_cancel,hG1]
  have hFixInv (γ : DeckGroup ν) (h : deck γ j₀=j₀) : deck γ⁻¹ j₀=j₀ := by
    have hh := (hMul γ⁻¹ γ j₀).symm
    simpa only [h,inv_mul_cancel,hOne] using hh
  have hOneSide (γ : DeckGroup ν) (hγ : deck γ j₀=j₀) (p : E4) :
      (L₁ : Measure E4) {p} ≤ (L₁ : Measure E4) {G γ p} := by
    refine the_actual_local_weak_bounds_dominate_the_transported_singleton
      (m₁ ∘ κ) L₁ p (G γ p) hBounds ?_
    intro ε hε
    have hFix (n : ℕ) : G γ (c j₀ (κ n)) = c j₀ (κ n) := by
      have h := (hCenter γ j₀ (κ n)).symm
      simpa only [hγ] using h
    have hPl' (R : ℝ) : ∀ᶠ n in atTop, ∀ p ∈ Metric.closedBall (0:E4) R,
        c j₀ (κ n)+s (κ n) • p ∈ U :=
      hκ.tendsto_atTop.eventually (hPl R)
    have hh := the_same_stabilizing_native_rotation_preserves_its_eventual_open_ball_mass
      (m₁ ∘ κ) (cutoff ∘ κ) (c j₀ ∘ κ) (s ∘ κ) U (G γ)
      (fun n => hs (κ n)) (fun n => hInt (κ n)) (fun n => hNon (κ n)) (fun n => hM₁ (κ n))
      hFix hPl' (fun n => hDeckIntegral (κ n) γ) p ε hε
    filter_upwards [hh] with n hn
    exact hn.le.trans (measure_mono Metric.ball_subset_closedBall)
  have hAtomSym (γ : DeckGroup ν) (hγ : deck γ j₀=j₀) (p : E4) :
      (L₁ : Measure E4) {G γ p} = (L₁ : Measure E4) {p} := by
    refine le_antisymm ?_ (hOneSide γ hγ p)
    simpa only [hInv γ p] using hOneSide γ⁻¹ (hFixInv γ hγ) (G γ p)
  let P := newHoles.filter (fun p => 0 < (L₁ : Measure E4) {p})
  have hP (p : E4) : p ∈ P ↔ 0 < (L₁ : Measure E4) {p} := by
    change p ∈ newHoles.filter (fun p => 0 < (L₁ : Measure E4) {p}) ↔ _
    rw [Finset.mem_filter]
    exact ⟨fun hh => hh.2, fun hp => ⟨hAtomIn p hp,hp⟩⟩
  have hPStable (γ : DeckGroup ν) (hγ : deck γ j₀=j₀) :
      G γ '' (P : Set E4) = P := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact (hP _).2 (by simpa only [hAtomSym γ hγ] using (hP _).1 hq)
    · intro hp
      refine ⟨G γ⁻¹ p,?_,hInv' γ p⟩
      exact (hP _).2 (by simpa only [hAtomSym γ⁻¹ (hFixInv γ hγ)] using (hP _).1 hp)
  obtain ⟨ι,d,hι,hd,hphys,hdp,hDisP,hRawBall,hEach,_⟩ :=
    hWindows P (fun p => (hP p).1)
  let a := κ ∘ ι
  let ball := fun n p => Metric.closedBall (c j₀ (a n)+s (a n) • p) (s (a n)*d n)
  let basePacket := fun n => ⋃ p ∈ P, ball n p
  let packet := fun n (j : Fin V') => ⋃ p ∈ P,
    Metric.closedBall (c j (a n)+s (a n) • G (move j) p) (s (a n)*d n)
  let Q := fun n => ⋃ γ : DeckGroup ν, G γ '' basePacket n
  let S := originalStrictSector ν G
  let total := ∑ p ∈ P, ((L₁ : Measure E4) {p}).toReal
  let totalOld := ∑ p ∈ P, ((L₀ : Measure E4) {T₀ p}).toReal


  have hBallMeas (n : ℕ) (p : E4) : MeasurableSet (ball n p) :=
    Metric.isClosed_closedBall.measurableSet
  have hBaseMeas (n : ℕ) : MeasurableSet (basePacket n) :=
    MeasurableSet.biUnion P.finite_toSet.countable (fun p _ => hBallMeas n p)
  have hPacketMeas (n : ℕ) (j : Fin V') : MeasurableSet (packet n j) :=
    MeasurableSet.biUnion P.finite_toSet.countable
      (fun _ _ => Metric.isClosed_closedBall.measurableSet)
  have hPacketImage (n : ℕ) (j : Fin V') :
      packet n j = G (move j) '' basePacket n := by
    have hOneBall (p : E4) :
        G (move j) '' ball n p =
          Metric.closedBall (c j (a n)+s (a n) • G (move j) p) (s (a n)*d n) := by
      dsimp only [ball]
      rw [the_actual_native_rotation_carries_its_closed_ball, map_add,map_smul,
        ← hCenter, hMove]
    ext x
    constructor
    · intro hx
      simp only [packet, mem_iUnion] at hx
      obtain ⟨p,hp,hx⟩ := hx
      rw [← hOneBall p] at hx
      obtain ⟨y,hy,rfl⟩ := hx
      refine ⟨y, ?_, rfl⟩
      change y ∈ ⋃ p ∈ P, ball n p
      exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp,hy⟩⟩
    · rintro ⟨y,hy,rfl⟩
      simp only [basePacket,mem_iUnion] at hy
      obtain ⟨p,hp,hy⟩ := hy
      simp only [packet,mem_iUnion]
      refine ⟨p,hp,?_⟩
      rw [← hOneBall p]
      exact ⟨y,hy,rfl⟩
  have hStabForward (n : ℕ) (γ : DeckGroup ν) (hh : deck γ j₀ = j₀)
      (x : E4) (hx : x ∈ basePacket n) : G γ x ∈ basePacket n := by
    simp only [basePacket,mem_iUnion] at hx ⊢
    obtain ⟨p,hp,hx⟩ := hx
    have hNoNew : G γ p ∈ (P : Set E4) := by
      rw [← hPStable γ hh]
      exact ⟨p,hp,rfl⟩
    refine ⟨G γ p,hNoNew,?_⟩
    have hMoved : G γ '' ball n p = ball n (G γ p) := by
      dsimp only [ball]
      rw [the_actual_native_rotation_carries_its_closed_ball,map_add,map_smul,← hCenter,hh]
    rw [← hMoved]
    exact ⟨x,hx,rfl⟩
  have hBaseStable (n : ℕ) (γ : DeckGroup ν) (hh : deck γ j₀=j₀) :
      G γ '' basePacket n = basePacket n := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hStabForward n γ hh y hy
    · intro hx
      exact ⟨G γ⁻¹ x,hStabForward n γ⁻¹ (hFixInv γ hh) x hx,hInv' γ x⟩
  have hSat (n : ℕ) : Q n = (⋃ j : Fin V', packet n j) ∧
      (∀ γ x, G γ x ∈ Q n ↔ x ∈ Q n) := by
    have hh := the_original_stabilizer_packet_uses_each_actual_sheet_exactly_once
      ν V' G hG deck hOne hMul j₀ move hMove (basePacket n) (hBaseStable n)
    refine ⟨?_ ,hh.2⟩
    have hEq : (fun j : Fin V' => G (move j) '' basePacket n) = packet n :=
      funext fun j => (hPacketImage n j).symm
    change (⋃ γ : DeckGroup ν, G γ '' basePacket n) = _
    exact hh.1.trans (congrArg (fun P : Fin V' → Set E4 => ⋃ j, P j) hEq)
  let Bmax := ∑ p ∈ P, ‖p‖
  let Rloc := Bmax+1
  have hNormP (p : E4) (hp : p ∈ P) : ‖p‖ ≤ Bmax :=
    Finset.single_le_sum (fun x _ => norm_nonneg x) hp
  have hBox (n : ℕ) (j : Fin V') (p : E4) (hp : ‖p‖ ≤ Bmax) :
      Metric.closedBall (c j (a n)+s (a n) • p) (s (a n)*d n) ⊆
        (fun x : E4 => c j (a n)+s (a n) • x) '' Metric.closedBall (0 : E4) Rloc := by
    intro x hx
    rw [← affine_actual_closedBall_image (c j (a n)) p (d:=d n) (hs (a n))] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    refine ⟨y,Metric.mem_closedBall.mpr ?_,rfl⟩
    calc
      dist y 0 ≤ dist y p + dist p 0 := dist_triangle y p 0
      _ ≤ d n+Bmax := add_le_add (Metric.mem_closedBall.mp hy) (by simpa only [dist_zero_right] using hp)
      _ ≤ Rloc := by dsimp only [Rloc]; linarith [(hdp n).2]
  have hBoxBase (n : ℕ) : basePacket n ⊆
      (fun x : E4 => c j₀ (a n)+s (a n) • x) '' Metric.closedBall (0 : E4) Rloc := by
    intro x hx
    simp only [basePacket,mem_iUnion] at hx
    obtain ⟨p,hp,hx⟩ := hx
    exact hBox n j₀ p (hNormP p hp) hx
  have hBoxPacket (n : ℕ) (j : Fin V') : packet n j ⊆
      (fun x : E4 => c j (a n)+s (a n) • x) '' Metric.closedBall (0 : E4) Rloc := by
    intro x hx
    simp only [packet,mem_iUnion] at hx
    obtain ⟨p,hp,hx⟩ := hx
    exact hBox n j (G (move j) p) (by simpa only [(G (move j)).norm_map] using hNormP p hp) hx
  have hDisj : ∀ᶠ n in atTop, Pairwise (fun i j : Fin V' => Disjoint (packet n i) (packet n j)) := by
    have ha := hκ.comp hι
    have hh := the_same_scale_actual_native_lifts_eventually_disjoin_their_bounded_images
      V' (fun j => c j ∘ a) (s ∘ a) (fun n => hs (a n))
      (fun i j hij => (hSep i j hij).comp ha.tendsto_atTop) Rloc
    filter_upwards [hh] with n hn i j hij
    exact (hn hij).mono (hBoxPacket n i) (hBoxPacket n j)
  have hSmallBase (R : ℝ) (hR : 0 < R) :
      ∀ᶠ n in atTop, basePacket n ⊆ Metric.ball x₀ R := by
    have ha := hκ.comp hι
    have hh := shrinking_affine_image_is_eventually_in_each_original_ball
      (c j₀) s x₀ Rloc R hcT hsT hR
    filter_upwards [ha.tendsto_atTop.eventually hh] with n hn
    exact (hBoxBase n).trans hn
  have hSmall (R : ℝ) (hR : 0 < R) : ∀ᶠ n in atTop, Q n ⊆ Metric.ball x₀ R := by
    filter_upwards [hSmallBase R hR] with n hn
    intro x hx
    change x ∈ ⋃ γ : DeckGroup ν, G γ '' basePacket n at hx
    obtain ⟨γ,y,hy,rfl⟩ := mem_iUnion.mp hx
    have hDist := (G γ).isometry.dist_eq y x₀
    rw [hGfix γ] at hDist
    simpa only [Metric.mem_ball,hDist] using hn hy
  obtain ⟨R₀,hR₀,hRU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hQU : ∀ᶠ n in atTop, Q n ⊆ U := (hSmall R₀ hR₀).mono (fun n hn => hn.trans hRU)
  have hQMeas (n : ℕ) : MeasurableSet (Q n) := by
    rw [(hSat n).1]
    exact MeasurableSet.iUnion (hPacketMeas n)
  have hBaseInQ (n : ℕ) : basePacket n ⊆ Q n := by
    intro x hx
    change x ∈ ⋃ γ : DeckGroup ν, G γ '' basePacket n
    exact mem_iUnion.mpr ⟨1,x,hx,hG1 x⟩
  have hEachInQ (n : ℕ) (j : Fin V') : packet n j ⊆ Q n := by
    rw [(hSat n).1]
    exact Set.subset_iUnion _ j


  have hOn (n : ℕ) (B : Set E4) (hB : MeasurableSet B) (hBU : B ⊆ U) :
      (∫ y in B, raw (a n) y) = (∫ y in B, cutoff (a n) y) :=
    setIntegral_congr_fun hB (fun y hy => (hRawEq (a n) (hBU hy)).symm)
  have hEachRaw : ∀ᶠ n in atTop, ∀ j, (∫ y in packet n j, raw (a n) y) =
      (∫ y in basePacket n, raw (a n) y) := by
    filter_upwards [hQU] with n hn j
    have hBU := (hBaseInQ n).trans hn
    have hWU := (hEachInQ n j).trans hn
    have hImgU : G (move j) '' basePacket n ⊆ U := by rwa [← hPacketImage n j]
    calc
      (∫ y in packet n j, raw (a n) y) = (∫ y in packet n j, cutoff (a n) y) :=
        hOn n _ (hPacketMeas n j) hWU
      _ = (∫ y in G (move j) '' basePacket n, cutoff (a n) y) := by rw [← hPacketImage]
      _ = (∫ y in basePacket n, cutoff (a n) y) :=
        hDeckIntegral (a n) (move j) _ (hBaseMeas n) hBU hImgU
      _ = (∫ y in basePacket n, raw (a n) y) := (hOn n _ (hBaseMeas n) hBU).symm
  have hEachReal (p : E4) (hp : p ∈ P) :
      Tendsto (fun n => ∫ y in ball n p, raw (a n) y) atTop
        (𝓝 ((L₁ : Measure E4) {p}).toReal) := by
    have h := (ENNReal.tendsto_toReal (measure_ne_top (L₁ : Measure E4) {p})).comp (hEach p hp)
    refine h.congr ?_
    intro n
    change ENNReal.toReal (ENNReal.ofReal (∫ y in ball n p, raw (a n) y)) = _
    apply ENNReal.toReal_ofReal
    apply setIntegral_nonneg (hBallMeas n p)
    intro y hy
    have hUy : y ∈ U := (hRawBall n p hp).1 hy
    exact (hRawEq (a n) hUy) ▸ hNon (a n) y
  have hBaseLim : Tendsto (fun n => ∫ y in basePacket n, raw (a n) y) atTop (𝓝 total) := by
    have hh := tendsto_finsetSum P hEachReal
    refine hh.congr ?_
    intro n
    have hI (p : E4) (hp : p ∈ P) : IntegrableOn (raw (a n)) (ball n p) μ :=
      (hRawInt (a n)).mono_set ((hRawBall n p hp).1.trans hUK)
    exact (integral_biUnion_finset P (fun p _ => hBallMeas n p) (hDisP n) hI).symm
  have hUpExact : ∀ᶠ n in atTop, (∫ y in Q n, raw (a n) y) =
      (V' : ℝ) * (∫ y in basePacket n, raw (a n) y) := by
    filter_upwards [hQU,hDisj,hEachRaw] with n hQU' hDisj' hEq
    have hf : Q n = ⋃ j ∈ (Finset.univ : Finset (Fin V')), packet n j := by
      rw [(hSat n).1]
      simp
    have hD : (↑(Finset.univ : Finset (Fin V')) : Set (Fin V')).Pairwise
        (fun i j => Disjoint (packet n i) (packet n j)) := by
      intro i _ j _ hij
      exact hDisj' hij
    have hI (j : Fin V') (hj : j ∈ (Finset.univ : Finset (Fin V'))) :
        IntegrableOn (raw (a n)) (packet n j) μ :=
      (hRawInt (a n)).mono_set ((hEachInQ n j).trans (hQU'.trans hUK))
    calc
      (∫ y in Q n, raw (a n) y) = ∑ j : Fin V', (∫ y in packet n j, raw (a n) y) := by
        rw [hf]
        exact integral_biUnion_finset Finset.univ (fun j _ => hPacketMeas n j) hD hI
      _ = ∑ _j : Fin V', (∫ y in basePacket n, raw (a n) y) :=
        Finset.sum_congr rfl (fun j _ => hEq j)
      _ = (V' : ℝ) * (∫ y in basePacket n, raw (a n) y) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hUpLim : Tendsto (fun n => ∫ y in Q n, raw (a n) y) atTop (𝓝 ((V' : ℝ)*total)) :=
    ((tendsto_const_nhds (x := (V' : ℝ))).mul hBaseLim).congr'
      (hUpExact.mono (fun n hn => hn.symm))
  have hνR : 0 < (ν : ℝ) := by exact_mod_cast hν
  have hDownExact : ∀ᶠ n in atTop, (∫ y in S ∩ Q n, raw (a n) y) =
      (∫ y in Q n, raw (a n) y)/(ν : ℝ) := by
    filter_upwards [hQU] with n hn
    have hh : ∀ γ : DeckGroup ν, (fun x => cutoff (a n) (G γ x)) =ᵐ[
        μ.restrict (Q n)] cutoff (a n) := by
      intro γ
      have sub : Q n ⊆ U ∩ (G γ) ⁻¹' U := by
        intro x hx
        exact ⟨hn hx,hn (((hSat n).2 γ x).2 hx)⟩
      exact ae_mono (Measure.restrict_mono_set μ sub) (hDeckAE (a n) γ)
    have hsEq := sector_mass_on_same_saturated_set ν G hG (cutoff (a n)) (hInt (a n))
      (Q n) (hQMeas n) (hSat n).2 hh
    have hSMeas : MeasurableSet (S ∩ Q n) :=
      (native_strict_sector_measurable ν G).inter (hQMeas n)
    have hSub : S ∩ Q n ⊆ U := Set.inter_subset_right.trans hn
    rw [hOn n _ hSMeas hSub,hOn n _ (hQMeas n) hn]
    change (∫ x in originalStrictSector ν G ∩ Q n, cutoff (a n) x) = _
    exact (eq_div_iff hνR.ne').mpr (by simpa only [mul_comm] using hsEq.symm)
  have hRealDiv : (V' : ℝ) * total / (ν : ℝ) = (V' : ℝ)/(ν : ℝ) * total := by ring
  have hDownLim : Tendsto (fun n => ∫ y in S ∩ Q n, raw (a n) y) atTop
      (𝓝 ((V' : ℝ)/(ν : ℝ)*total)) := by
    rw [← hRealDiv]
    exact (hUpLim.div_const (ν : ℝ)).congr' (hDownExact.mono (fun n hn => hn.symm))
  have hOldSum : totalOld = total := by
    apply Finset.sum_congr rfl
    intro p hp
    exact (congrArg ENNReal.toReal (hAtomSame p)).symm
  have hUpBound : (V' : ℝ)*total ≤ E := by
    apply le_of_tendsto hUpLim
    filter_upwards [hQU] with n hn
    rw [hOn n _ (hQMeas n) hn]
    exact (setIntegral_le_integral (hInt (a n)) (Eventually.of_forall (hNon (a n)))).trans (hCutBudget (a n))
  have hDownBound : (V' : ℝ)/(ν : ℝ)*total ≤ E/(ν : ℝ) := by
    rw [← hRealDiv]
    exact div_le_div_of_nonneg_right hUpBound hνR.le
  exact ⟨P,hP,hPStable,fun p _ => hAtomSame p,ι,d,hι,hd,hphys,hdp,hPacketImage,
    fun n => (hSat n).1,fun n => (hSat n).2,hQU.and hDisj,hSmall,hPacketMeas,hEachRaw,
    hBaseLim,hUpLim,hDownLim,hOldSum,hUpBound,hDownBound⟩


set_option maxHeartbeats 26000000 in
theorem the_same_captured_native_atom_orbit_has_its_actual_equivariant_fibre_and_sector_budget :
    ExpectedWholeB2814OriginalSameAtomicDeckOrbitSectorBudget.{v} := by
  classical
  intro ν ell hνinst E x₀ K₀ O U θ g A J sourceIndex raw density D Rot
    hν hE hK hO hU hx₀ hUO hOK hθ hθRange hθOne hMetric hMetricPos hRows hA hGMetric hGA hBudget
  have hWhole := @the_same_captured_native_orbit_has_its_actual_finite_atomic_defect.{v}
    ν ell hνinst E x₀ K₀ O U θ g A J sourceIndex
    hν hE hK hO hU hx₀ hUO hOK hθ hθRange hθOne hMetric hMetricPos hRows hA hGMetric hGA hBudget
  obtain ⟨N,σ,energy,axis,center,radius,bad,L,physical,rep,upCenter,upRadius,deckIndex,
    fOld,qOld,moveOld,hFam,hLift,hSharp,hMax,hCapture,hOldProfile,hOldMove,hFurther⟩ := hWhole
  let G : NativeAction ν := fun γ => spatialRotationIso (finiteDeckCircle ν γ)
  let asInt := fun γ : DeckGroup ν => Int.ofNat (Multiplicative.toAdd γ).val
  have hCut n := the_actual_native_curvature_cutoff_keeps_its_own_energy K₀ U θ g (A n) (J n)
    hK (hUO.trans hOK) hθ hθRange hθOne hMetric hMetricPos (hA n) (hRows n).2.1
  have hNativeDeck n := the_same_actual_native_weak_deck_source_keeps_every_physical_image_mass
    ν ell x₀ K₀ O U θ g (A n) (J n) hK hO hU hUO hOK hθ hθRange hθOne hMetric hMetricPos
    (hRows n) (hA n) hGMetric (hGA n)
  refine ⟨N,σ,energy,axis,center,radius,bad,L,physical,rep,upCenter,upRadius,deckIndex,
    fOld,qOld,moveOld,hFam,hLift,hSharp,hMax,hCapture,hOldProfile,hOldMove,?_⟩
  intro ρ hρ eNew aNew cNew rNew newBad V' newPhysical newRep
    newUpCenter newUpRadius newDeckIndex hCandidate hNewLift
  obtain ⟨fNew,qNew,moveNew,hNewProfile,hNewMove,hMatch⟩ :=
    hFurther ρ hρ eNew aNew cNew rNew newBad V' newPhysical newRep
      newUpCenter newUpRadius newDeckIndex hCandidate hNewLift
  refine ⟨fNew,qNew,moveNew,hNewProfile,hNewMove,hMatch,?_⟩
  let j := newRep 0
  obtain ⟨i,τ,z₀,r₀,hτ,hR₀,hz,hr,_hUnif,_hAgree,hPlateau,_hOff₀,_hOff₁,
    _hCompact,_hAE,_hMass,hEnergy,hAtom⟩ := hMatch j
  let stage := fun n => sourceIndex (σ (ρ (τ n)))
  let rawStage := raw ∘ stage
  let cutoffStage := density ∘ stage
  let sNew := newUpRadius j ∘ τ
  let cUp := fun k : Fin V' => newUpCenter k ∘ τ
  let pOld := upCenter i ∘ ρ ∘ τ
  let sOld := upRadius i ∘ ρ ∘ τ
  let z := fun n => (sOld n)⁻¹ • (cUp j n - pOld n)
  let r := fun n => sNew n / sOld n
  let T := fun n (p : E4) => z n + r n • p
  let T₀ := fun (p : E4) => z₀ + r₀ • p
  let u := fun n p => (sOld n)^4 * cutoffStage n (pOld n+sOld n • p)
  let w := fun n p => (sNew n)^4 * cutoffStage n (cUp j n+sNew n • p)
  let f := fun p => fOld (physical i) ((G (moveOld i)).symm p)
  let gNew := fun p => fNew ((G (moveNew j)).symm p)
  let oldHoles := (bad (physical i)).image (G (moveOld i))
  let newHoles := newBad.image (G (moveNew j))
  have hsOld (n : ℕ) : 0 < sOld n := hLift.2.2.2.1 i (ρ (τ n))
  have hsNew (n : ℕ) : 0 < sNew n := hNewLift.2.2.2.1 j (τ n)
  have hAnc :=
    the_actual_positive_affine_limit_gives_a_cofinal_two_way_comparison
      hsOld hsNew z₀ r₀ hR₀ hz hr
  obtain ⟨F,hBase,hEquiv,hCmp,hUnique⟩ :=
    a_single_matched_native_representative_determines_its_entire_old_equivariant_fibre
      ν N L V' x₀ axis center radius physical rep upCenter upRadius deckIndex
      aNew cNew rNew newPhysical newRep newUpCenter newUpRadius newDeckIndex
      hLift hNewLift ρ τ hρ hτ i hAnc
  have hSourceMove (k : Fin V') : newDeckIndex (moveNew k) j = k := by
    have h := hNewMove k
    rw [Subsingleton.elim (newPhysical k) (0 : Fin 1)] at h
    exact h
  have hNewCount : V' = (if aNew then 1 else ν) := by
    have hh := hNewLift.2.2.1 (0 : Fin 1)
    have he : ((Finset.univ : Finset (Fin V')).filter fun k => newPhysical k = (0 : Fin 1)) =
        (Finset.univ : Finset (Fin V')) := by
      ext k
      simp [Subsingleton.elim (newPhysical k) (0 : Fin 1)]
    rw [he, Finset.card_univ, Fintype.card_fin] at hh
    exact hh
  have hOldCount : V' = (if axis (physical i) then 1 else ν) := by
    have hf := Fintype.card_congr F
    rw [Fintype.card_fin, Fintype.card_subtype] at hf
    exact hf.trans (hLift.2.2.1 (physical i))
  have hG : originalDeckRows ν G := by
    intro k x
    dsimp only [G]
    rw [finiteDeckCircle_intCast]
    rfl
  have hGRead (γ : DeckGroup ν) (x : E4) : G γ x = ASDAdjoint.deckCoordinates ν (asInt γ) x := rfl
  have hOldDeck := hLift.2.2.2.2.2.2.2.2.2.1
  have hNewDeck := hNewLift.2.2.2.2.2.2.2.2.2.1
  have hOldLabel (k : Fin V') : (F k).1 = deckIndex (moveNew k) i := by
    have h := hEquiv j (moveNew k)
    rwa [hSourceMove k,hBase] at h
  have hNewC (k : Fin V') (n : ℕ) : cUp k n = G (moveNew k) (cUp j n) := by
    have h := (hNewDeck (moveNew k) j (τ n)).2.2
    rw [hSourceMove k, ← hGRead] at h
    exact h
  have hNewR (k : Fin V') (n : ℕ) : newUpRadius k (τ n) = sNew n := by
    have h := (hNewDeck (moveNew k) j (τ n)).2.1
    rwa [hSourceMove k] at h
  have hOldC (k : Fin V') (n : ℕ) :
      upCenter (F k).1 (ρ (τ n)) = G (moveNew k) (pOld n) := by
    rw [hOldLabel k]
    exact ((hOldDeck (moveNew k) i (ρ (τ n))).2.2).trans (hGRead _ _).symm
  have hOldR (k : Fin V') (n : ℕ) : upRadius (F k).1 (ρ (τ n)) = sOld n := by
    rw [hOldLabel k]
    exact (hOldDeck (moveNew k) i (ρ (τ n))).2.1
  have hAffineAll (k : Fin V') :
      Tendsto (fun n => newUpRadius k (τ n) / upRadius (F k).1 (ρ (τ n))) atTop (𝓝 r₀) ∧
      Tendsto (fun n => (upRadius (F k).1 (ρ (τ n)))⁻¹ •
        (newUpCenter k (τ n)-upCenter (F k).1 (ρ (τ n)))) atTop (𝓝 (G (moveNew k) z₀)) := by
    refine ⟨hr.congr ?_, ((G (moveNew k)).continuous.tendsto z₀ |>.comp hz).congr ?_⟩
    · intro n
      change r n = _
      rw [hNewR k n,hOldR k n]
    · intro n
      change G (moveNew k) ((sOld n)⁻¹ • (cUp j n - pOld n)) =
        (upRadius (F k).1 (ρ (τ n)))⁻¹ • (cUp k n - upCenter (F k).1 (ρ (τ n)))
      rw [map_smul,map_sub,hOldR k n,hNewC k n,hOldC k n]
  have hNewLim := hNewLift.2.2.2.2.1
  have hFixX (γ : DeckGroup ν) : G γ x₀ = x₀ :=
    original_orthogonal_deck_limit_fixes_the_same_basepoint (G γ) x₀
      (newUpCenter j) (newUpCenter (newDeckIndex γ j))
      (hNewLim j).1 (hNewLim (newDeckIndex γ j)).1
      (fun n => ((hNewDeck γ j n).2.2).trans (hGRead γ _).symm)
  have hD (γ : DeckGroup ν) : D (asInt γ) = G γ := by
    funext x
    change x₀+G γ (x-x₀) = G γ x
    rw [map_sub,hFixX γ]
    abel
  have hDeckAE (n : ℕ) (γ : DeckGroup ν) :
      (fun x => cutoffStage n (G γ x)) =ᵐ[((volume : Measure E4).restrict (U ∩ (G γ) ⁻¹' U))] cutoffStage n := by
    simpa only [cutoffStage, Function.comp_apply, ← hD γ] using (hNativeDeck (stage n)).2.2.1 (asInt γ)
  have hDeckIntegral (n : ℕ) (γ : DeckGroup ν) (Q : Set E4) (hQ : MeasurableSet Q)
      (hQU : Q ⊆ U) (hGQU : G γ '' Q ⊆ U) :
      (∫ x in G γ '' Q, cutoffStage n x) = (∫ x in Q, cutoffStage n x) := by
    have hDQ : D (asInt γ) '' Q ⊆ U :=
      (congrArg (fun f : E4 → E4 => f '' Q ⊆ U) (hD γ).symm).mp hGQU
    have h := (hNativeDeck (stage n)).2.2.2 (asInt γ) Q hQ hQU hDQ
    have hImage : (∫ x in D (asInt γ) '' Q, cutoffStage n x) =
        (∫ x in Q, cutoffStage n x) := h.2.1
    exact (congrArg (fun f : E4 → E4 =>
      (∫ x in f '' Q, cutoffStage n x) = (∫ x in Q, cutoffStage n x)) (hD γ)).mp hImage
  refine ⟨i,τ,z₀,r₀,F,hτ,hR₀,hz,hr,hBase,hEquiv,hCmp,hUnique,hNewCount,hOldCount,hAffineAll,hEnergy,?_⟩


  have hMoveCenter (γ : DeckGroup ν) (k : Fin V') (n : ℕ) :
      cUp (newDeckIndex γ k) n = G γ (cUp k n) :=
    ((hNewDeck γ k (τ n)).2.2).trans (hGRead γ _).symm
  have hSepC := hNewLift.2.2.2.2.2.1
  have hSepSame (k k' : Fin V') (hkk' : k ≠ k') :
      Tendsto (fun n => sNew n/sNew n + sNew n/sNew n + dist (cUp k n) (cUp k' n)/sNew n)
        atTop atTop := by
    have h := (hSepC k k' hkk').comp hτ.tendsto_atTop
    refine h.congr ?_
    intro n
    change newUpRadius k (τ n) / newUpRadius k' (τ n) +
        newUpRadius k' (τ n) / newUpRadius k (τ n) +
        dist (cUp k n) (cUp k' n) / newUpRadius k (τ n) = _
    rw [hNewR k n,hNewR k' n]
  have hPl' (R : ℝ) : ∀ᶠ n in atTop, ∀ p ∈ Metric.closedBall (0 : E4) R,
      cUp j n+sNew n • p ∈ U :=
    (hPlateau R).mono (fun _ hn p hp => (hn p hp).1)
  have hCLim : Tendsto (cUp j) atTop (𝓝 x₀) := (hNewLim j).1.comp hτ.tendsto_atTop
  have hSLim : Tendsto sNew atTop (𝓝 0) := (hNewLim j).2.comp hτ.tendsto_atTop
  have hOne := hNewLift.2.2.2.2.2.2.1
  have hMul := hNewLift.2.2.2.2.2.2.2.1
  obtain ⟨m₀,m₁,κ,S₀,S₁,L₀,L₁,hκ,hStage,hStageMass,hS₀,hS₁,hSameMass,hMassBound,
    hRead₀,hRead₁,hPole₀,hPole₁,hLocal₀,hLocal₁,hDiffuse₀,hDiffuse₁,hAtoms,hMap,hWindows⟩ := hAtom
  have hBudgetAtom :=
    the_actual_native_weak_atom_packet_has_its_saturated_real_sector_energy
      ν V' hν E x₀ G hG hFixX K₀ U hU hx₀ (hUO.trans hOK) rawStage cutoffStage
      (fun n => (hCut (stage n)).1) (fun n => (hCut (stage n)).2.1)
      (fun n => (hCut (stage n)).2.2.1) (fun n => (hCut (stage n)).2.2.2.2.1)
      (fun n => (hCut (stage n)).2.2.2.2.2.trans (hBudget (stage n))) hDeckAE hDeckIntegral
      pOld sOld cUp sNew j moveNew newDeckIndex hOne hMul hSourceMove hMoveCenter
      hCLim hSLim hsNew hSepSame hPl' T T₀ m₀ m₁ L₀ L₁ κ hκ newHoles
      (fun n => (hStage n).2) hLocal₁ (fun p => (hAtoms p).2.1)
      (fun p hp => ((hAtoms p).2.2 hp).1) hWindows
  exact ⟨m₀,m₁,κ,S₀,S₁,L₀,L₁,hκ,hStage,hStageMass,hS₀,hS₁,hSameMass,hMassBound,
    hRead₀,hRead₁,hPole₀,hPole₁,hLocal₀,hLocal₁,hDiffuse₀,hDiffuse₁,hAtoms,hMap,hWindows,hBudgetAtom⟩

end KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeAtomicOrbitHasItsActualSectorBudget
