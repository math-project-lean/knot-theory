import KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport
import KnotHolonomy.ProofExecution20261113.OriginalPuncturedMaximalDeckAtlasEventuallyCapturesItsActualCandidates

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
namespace KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity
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
open _root_.KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowDeckOrbitsHaveTheirActualPhysicalSectorMass (NativeAction)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalMaximalNativeCyclicAtlasHasItsActualFullLiftEnergy.TransportSupport
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum.PunctureSupport
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedMaximalDeckAtlasEventuallyCapturesItsActualCandidates
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedMaximalDeckAtlasEventuallyCapturesItsActualCandidates.CaptureSupport
open _root_.KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport
open private spatialRotationIso finiteDeckCircle from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

/-- The candidate uses precisely its supplied original singleton sphere and
lifted deck cover. Its compact convergence on each sheet is not an
extra hypothesis and the finite exceptional points really rotate. -/
private theorem the_same_singleton_candidate_keeps_its_actual_lifted_punctured_read
    (ν : ℕ) [NeZero ν] (x₀ : E4) (U : Set E4) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (density : ℕ → E4 → ℝ) (he : ∀ n, Integrable (density n) (volume : Measure E4))
    (sourceIndex σ : ℕ → ℕ) (eNew : ℝ) (aNew : Bool)
    (center : ℕ → E4) (radius : ℕ → ℝ) (hRadius : ∀ n, 0 < radius n)
    (bad : Finset E4) (fEnergy : E4 → ℝ) (qOriginal : ℕ → E4 → ℝ)
    (hProfile : NativeRoundPuncturedRead.{v} density sourceIndex σ center radius eNew bad fEnergy qOriginal)
    (V' : ℕ) (physical : Fin V' → Fin 1) (rep : Fin 1 → Fin V')
    (upCenter : Fin V' → ℕ → E4) (upRadius : Fin V' → ℕ → ℝ)
    (deckIndex : DeckGroup ν → Fin V' ≃ Fin V')
    (hSaved : FixedActualPuncturedOrbitLiftRows ν x₀ 1 V' (fun _ => aNew) (fun _ => center) (fun _ => radius)
      physical rep upCenter upRadius deckIndex)
    (hNative : ∀ (n : ℕ) (k : ℤ) (P : Set E4), MeasurableSet P → P ⊆ U →
      (fun x => x₀ + integerDeck ν k (x-x₀)) '' P ⊆ U →
      (∫ x in (fun x => x₀ + integerDeck ν k (x-x₀)) '' P, density n x) = ∫ x in P, density n x) :
    let G : NativeAction ν := fun γ => spatialRotationIso (finiteDeckCircle ν γ)
    ∃ move : Fin V' → DeckGroup ν,
      (∀ j, deckIndex (move j) (rep (physical j)) = j) ∧
      ∀ j,
        let F := fun x => fEnergy ((G (move j)).symm x)
        let Q := fun n (x : E4) => (upRadius j n)^4 *
          density (sourceIndex (σ n)) (upCenter j n + upRadius j n • x)
        OffFiniteNativeMassConvergence (bad.image (G (move j))) Q F ∧
        Integrable F (volume : Measure E4) ∧
        (∫ x, F x ∂(volume : Measure E4)) = eNew := by
  classical
  let μ : Measure E4 := volume
  let G : NativeAction ν := fun γ => spatialRotationIso (finiteDeckCircle ν γ)
  let asInt := fun γ : DeckGroup ν => Int.ofNat (Multiplicative.toAdd γ).val
  let stage := sourceIndex ∘ σ
  let D := fun k (x : E4) => x₀ + integerDeck ν k (x-x₀)
  obtain ⟨hRep,hRepRead,_,_,hBase,_,_,_,hTransitive,hDeckRead,_⟩ := hSaved
  obtain ⟨_,_,_,_,eSphere,b,hSphereInt,_,_,hPull,hInt,_,hqInt,_,hLocal,hMoment,hTotal⟩ := hProfile
  have hRound : (∫ x, fEnergy x ∂μ) = eNew :=
    (the_same_punctured_profile_retains_its_actual_total_round_energy eSphere hSphereInt b fEnergy hPull).trans
      hTotal.symm
  let repChart := fun n (x : E4) => center n + radius n • x
  let repQ := fun n x => (radius n)^4 * density (stage n) (repChart n x)
  let sheetChart := fun j n (x : E4) => upCenter j n + upRadius j n • x
  let sheetQ := fun j n x => (upRadius j n)^4 * density (stage n) (sheetChart j n x)
  have hRepAE (n : ℕ) : qOriginal n =ᵐ[μ] repQ n :=
    actual_quartic_read_of_every_measurable_moment (density (stage n)) (qOriginal n)
      (center n) (radius n) (hRadius n) (he _) (hqInt n) (hMoment n)
  have hGRead (γ : DeckGroup ν) (x : E4) :
      G γ x = ASDAdjoint.deckCoordinates ν (asInt γ) x := rfl
  have hMove (j : Fin V') : ∃ γ, deckIndex γ (rep (physical j)) = j :=
    hTransitive _ j (hRep (physical j))
  choose move hmoves using hMove
  let j₀ := rep (0 : Fin 1)
  have hFix (γ : DeckGroup ν) : G γ x₀ = x₀ :=
    original_orthogonal_deck_limit_fixes_the_same_basepoint (G γ) x₀
      (upCenter j₀) (upCenter (deckIndex γ j₀)) (hBase j₀).1 (hBase (deckIndex γ j₀)).1
      (fun n => (hDeckRead γ j₀ n).2.2.trans (hGRead γ _).symm)
  have hD (γ : DeckGroup ν) : D (asInt γ) = G γ := by
    funext x
    change x₀ + G γ (x-x₀) = G γ x
    rw [map_sub,hFix γ]
    abel
  have hCenter (j : Fin V') (n : ℕ) : upCenter j n = G (move j) (center n) := by
    have hh := (hDeckRead (move j) (rep (physical j)) n).2.2
    rw [hmoves j, (hRepRead (physical j) n).1] at hh
    exact hh.trans (hGRead (move j) _).symm
  have hRad (j : Fin V') (n : ℕ) : upRadius j n = radius n := by
    have hh := (hDeckRead (move j) (rep (physical j)) n).2.1
    rwa [hmoves j, (hRepRead (physical j) n).2] at hh
  obtain ⟨d₀,hd₀,hB₀⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hSheetIn (j : Fin V') (R : ℝ) :
      ∀ᶠ n in atTop, sheetChart j n '' Metric.closedBall 0 R ⊆ U :=
    (shrinking_affine_image_is_eventually_in_each_original_ball (upCenter j) (upRadius j)
      x₀ R d₀ (hBase j).1 (hBase j).2 hd₀).mono (fun _ h => h.trans hB₀)
  have hRepIn (R : ℝ) : ∀ᶠ n in atTop, repChart n '' Metric.closedBall 0 R ⊆ U := by
    filter_upwards [hSheetIn j₀ R] with n hn
    simpa only [sheetChart,repChart,j₀,(hRepRead (0 : Fin 1) n).1,(hRepRead (0 : Fin 1) n).2] using hn
  refine ⟨move,hmoves,?_⟩
  intro j
  let rot := G (move j)
  have hSheet : OffFiniteNativeMassConvergence (bad.image rot) (sheetQ j) (fun x => fEnergy (rot.symm x)) := by
    apply off_finite_mass_reads_survive_the_actual_orthogonal_sheet rot bad qOriginal (sheetQ j) fEnergy hLocal
    intro R
    let B := Metric.closedBall (0 : E4) R
    filter_upwards [hRepIn R,hSheetIn j R] with n hnRep hnSheet
    have hSheetGeom : (fun x : E4 => rot (center n) + radius n • x) '' B ⊆ U := by
      simpa only [sheetChart,hCenter,hRad,rot,B] using hnSheet
    have hSameAE := orthogonal_sheet_quartic_restrictions_are_the_same_native_read
      rot U (density (stage n)) (center n) (radius n) R (hRadius n) (he _) (by
        intro P hP hPU hGP
        have hPR : D (asInt (move j)) '' P ⊆ U := by
          rw [hD (move j)]
          exact hGP
        have hh := hNative (stage n) (asInt (move j)) P hP hPU hPR
        change (∫ x in D (asInt (move j)) '' P,density (stage n) x) = ∫ x in P,density (stage n) x at hh
        rwa [hD (move j)] at hh) hnRep hSheetGeom
    have hComp : (fun x => repQ n (rot.symm x)) =ᵐ[μ] (fun x => qOriginal n (rot.symm x)) :=
      rot.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp (hRepAE n).symm
    have hSame : sheetQ j n =ᵐ[μ.restrict B] fun x => repQ n (rot.symm x) := by
      simpa only [sheetQ,sheetChart,repQ,repChart,hCenter,hRad,rot,B] using hSameAE
    exact hSame.trans (ae_mono Measure.restrict_le_self hComp)
  exact ⟨hSheet,rot.symm.measurePreserving.integrable_comp_of_integrable hInt,
    (original_rotated_profile_keeps_its_exact_integral_and_ball_difference rot (qOriginal 0) fEnergy 1).1.trans hRound⟩

def ExpectedWholeB2804OriginalNativeOrbitDensityMatch : Prop :=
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
          ∀ j : Fin V', ∃ (i : Fin L) (τ : ℕ → ℕ) (z₀ : E4) (r₀ : ℝ),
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
            eNew = roundEnergy (physical i)

set_option maxHeartbeats 19000000 in
theorem the_same_captured_native_orbit_has_its_actual_affine_limit_and_sphere_energy :
    ExpectedWholeB2804OriginalNativeOrbitDensityMatch.{v} := by
  classical
  intro ν ell hνinst E x₀ K₀ O U θ g A J sourceIndex raw density D Rot
    hν hE hK hO hU hx₀ hUO hOK hθ hθRange hθOne hMetric hMetricPos hRows hA hGMetric hGA hBudget
  let μ : Measure E4 := volume
  let G : NativeAction ν := fun γ => spatialRotationIso (finiteDeckCircle ν γ)
  have hOldWhole :=
    the_original_punctured_maximal_deck_atlas_eventually_captures_its_actual_candidates.{v}
      ν ell E x₀ K₀ O U θ g A J sourceIndex hν hE hK hO hU hx₀ hUO hOK
      hθ hθRange hθOne hMetric hMetricPos hRows hA hGMetric hGA hBudget
  obtain ⟨N,σ,energy,axis,center,radius,bad,L,physical,rep,upCenter,upRadius,deckIndex,
    hFam,hLift,hSharp,hMax,hCapture⟩ := hOldWhole
  have hSharpKeep := hSharp
  obtain ⟨fOld,qOld,hOldProfile,moveOld,hOldMove,hOldCompact,hOldEnergy,_hOldRemaining⟩ := hSharp
  have hOldFInt (k : Fin N) : Integrable (fOld k) μ := by
    obtain ⟨_,_,_,_,_,_,h⟩ := hOldProfile k
    exact h.2.2.2.2.1
  have hCut n :=
    the_actual_native_curvature_cutoff_keeps_its_own_energy K₀ U θ g (A n) (J n)
      hK (hUO.trans hOK) hθ hθRange hθOne hMetric hMetricPos (hA n) (hRows n).2.1
  have he (n : ℕ) : Integrable (density n) μ := (hCut n).2.1
  have hNon (n : ℕ) (x : E4) : 0 ≤ density n x := (hCut n).2.2.1 x
  have hNative n :=
    the_same_actual_native_weak_deck_source_keeps_every_physical_image_mass
      ν ell x₀ K₀ O U θ g (A n) (J n) hK hO hU hUO hOK hθ hθRange hθOne hMetric hMetricPos
      (hRows n) (hA n) hGMetric (hGA n)
  have hNativeDeck (n : ℕ) (k : ℤ) (P : Set E4) (hP : MeasurableSet P)
      (hPU : P ⊆ U) (hDPU : D k '' P ⊆ U) :
      (∫ x in D k '' P,density n x) = ∫ x in P,density n x :=
    ((hNative n).2.2.2 k P hP hPU hDPU).2.1
  refine ⟨N,σ,energy,axis,center,radius,bad,L,physical,rep,upCenter,upRadius,deckIndex,
    fOld,qOld,moveOld,hFam,hLift,hSharpKeep,hMax,hCapture,hOldProfile,hOldMove,?_⟩
  intro ρ hρ eNew aNew cNew rNew newBad V' newPhysical newRep newUpCenter newUpRadius newDeckIndex hCandidate hNewLift
  obtain ⟨fNew,qNew,hNewProfile⟩ := hCandidate.2.2.2.2 (0 : Fin 1)
  have hNewRad (n : ℕ) : 0 < rNew n := hCandidate.2.2.1 (0 : Fin 1) n
  obtain ⟨moveNew,hNewMove,hNewReads⟩ :=
    the_same_singleton_candidate_keeps_its_actual_lifted_punctured_read.{v}
      ν x₀ U hU hx₀ density he sourceIndex (σ ∘ ρ) eNew aNew cNew rNew hNewRad newBad fNew qNew
      hNewProfile V' newPhysical newRep newUpCenter newUpRadius newDeckIndex hNewLift hNativeDeck
  obtain ⟨C,hC,hEventually,hMatched⟩ :=
    hCapture ρ hρ eNew aNew cNew rNew newBad V' newPhysical newRep newUpCenter newUpRadius newDeckIndex
      hCandidate hNewLift
  refine ⟨fNew,qNew,moveNew,hNewProfile,hNewMove,?_⟩
  intro j
  obtain ⟨i,τ,z₀,r₀,hτ,hPositive,hz,hr,hUnif,hAffine,hPlateau⟩ := hMatched j
  let z := fun n => (upRadius i (ρ (τ n)))⁻¹ • (newUpCenter j (τ n)-upCenter i (ρ (τ n)))
  let r := fun n => newUpRadius j (τ n)/upRadius i (ρ (τ n))
  let ψ₀ := fun n (x : E4) => upCenter i (ρ (τ n)) + upRadius i (ρ (τ n)) • x
  let ψ₁ := fun n (x : E4) => newUpCenter j (τ n) + newUpRadius j (τ n) • x
  let u := fun n x => (upRadius i (ρ (τ n)))^4 *
    density (sourceIndex (σ (ρ (τ n)))) (ψ₀ n x)
  let w := fun n x => (newUpRadius j (τ n))^4 *
    density (sourceIndex (σ (ρ (τ n)))) (ψ₁ n x)
  let f : E4 → ℝ := fun x => fOld (physical i) ((G (moveOld i)).symm x)
  let gNew : E4 → ℝ := fun x => fNew ((G (moveNew j)).symm x)
  let oldHoles := (bad (physical i)).image (G (moveOld i))
  let newHoles := newBad.image (G (moveNew j))
  have hRpos (n : ℕ) : 0 < r n := div_pos
    (hNewLift.2.2.2.1 j (τ n)) (hLift.2.2.2.1 i (ρ (τ n)))
  have hUi (n : ℕ) : Integrable (u n) μ :=
    actual_native_positive_affine_quartic_density_is_integrable (upCenter i (ρ (τ n)))
      (upRadius i (ρ (τ n))) (hLift.2.2.2.1 i (ρ (τ n))) _ (he _)
  have hWi (n : ℕ) : Integrable (w n) μ :=
    actual_native_positive_affine_quartic_density_is_integrable (newUpCenter j (τ n))
      (newUpRadius j (τ n)) (hNewLift.2.2.2.1 j (τ n)) _ (he _)
  have hUP (n : ℕ) : ∀ᵐ x ∂μ, 0 ≤ u n x :=
    Filter.Eventually.of_forall fun _ => mul_nonneg
      (pow_nonneg (hLift.2.2.2.1 i (ρ (τ n))).le _) (hNon _ _)
  have hWP (n : ℕ) : ∀ᵐ x ∂μ, 0 ≤ w n x :=
    Filter.Eventually.of_forall fun _ => mul_nonneg
      (pow_nonneg (hNewLift.2.2.2.1 j (τ n)).le _) (hNon _ _)
  have hIOld : Integrable f μ :=
    (G (moveOld i)).symm.measurePreserving.integrable_comp_of_integrable (hOldFInt (physical i))
  obtain ⟨hNewCompact,hINew,hEnNew⟩ := hNewReads j
  have hOldOff : OffFiniteNativeMassConvergence oldHoles u f := by
    intro K hK hSep
    exact (hOldCompact i K hK hSep).comp ((hρ.comp hτ).tendsto_atTop)
  have hNewOff : OffFiniteNativeMassConvergence newHoles w gNew := by
    intro K hK hSep
    exact (hNewCompact K hK hSep).comp hτ.tendsto_atTop
  have hIdent := the_actual_native_punctured_affine_limits_keep_their_same_full_density
    oldHoles newHoles u w f gNew z r z₀ r₀ hRpos hPositive.1 hz hr hUnif
    (fun n => ⟨hUi n,hWi n⟩) (fun n => ⟨hUP n,hWP n⟩) hIOld hINew hOldOff hNewOff
    (fun n x => (hAffine n x).2)
  obtain ⟨hCompact,hAE,hMass⟩ := hIdent
  have hNewEnergy : eNew = energy (physical i) :=
    hEnNew.symm.trans (hMass.trans (hOldEnergy i))
  exact ⟨i,τ,z₀,r₀,hτ,hPositive.1,hz,hr,hUnif,hAffine,hPlateau,hOldOff,hNewOff,
    hCompact,hAE,hMass,hNewEnergy⟩

end KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity
