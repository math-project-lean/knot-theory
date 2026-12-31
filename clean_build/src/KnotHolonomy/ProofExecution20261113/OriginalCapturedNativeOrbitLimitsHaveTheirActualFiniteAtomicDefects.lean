import KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity
import KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.CapturedSupport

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
namespace KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects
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

open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.CapturedSupport

def ExpectedWholeB2809OriginalCapturedFiniteAtoms : Prop :=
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
            eNew = roundEnergy (physical i) ∧
            ActualOriginalCapturedAtomicDefect E (fun n => raw (sourceIndex (σ (ρ (τ n))))) U
              (fun n => upCenter i (ρ (τ n))) (fun n => newUpCenter j (τ n))
              (fun n => upRadius i (ρ (τ n))) (fun n => newUpRadius j (τ n))
              z r z₀ r₀ u w f gNew oldHoles newHoles


set_option maxHeartbeats 22000000 in
theorem the_same_captured_native_orbit_has_its_actual_finite_atomic_defect :
    ExpectedWholeB2809OriginalCapturedFiniteAtoms.{v} := by
  classical
  intro ν ell hνinst E x₀ K₀ O U θ g A J sourceIndex raw density D Rot
    hν hE hK hO hU hx₀ hUO hOK hθ hθRange hθOne hMetric hMetricPos hRows hA hGMetric hGA hBudget
  let G : NativeAction ν := fun γ => spatialRotationIso (finiteDeckCircle ν γ)
  have hOriginal := @the_same_captured_native_orbit_has_its_actual_affine_limit_and_sphere_energy.{v}
    ν ell hνinst E x₀ K₀ O U θ g A J sourceIndex
    hν hE hK hO hU hx₀ hUO hOK hθ hθRange hθOne hMetric hMetricPos hRows hA hGMetric hGA hBudget
  obtain ⟨N,σ,energy,axis,center,radius,bad,L,physical,rep,upCenter,upRadius,deckIndex,
    fOld,qOld,moveOld,hFam,hLift,hSharp,hMax,hCapture,hOldProfile,hOldMove,hCandidates⟩ := hOriginal
  have hCut n :=
    the_actual_native_curvature_cutoff_keeps_its_own_energy K₀ U θ g (A n) (J n)
      hK (hUO.trans hOK) hθ hθRange hθOne hMetric hMetricPos (hA n) (hRows n).2.1
  refine ⟨N,σ,energy,axis,center,radius,bad,L,physical,rep,upCenter,upRadius,deckIndex,
    fOld,qOld,moveOld,hFam,hLift,hSharp,hMax,hCapture,hOldProfile,hOldMove,?_⟩
  intro ρ hρ eNew aNew cNew rNew newBad V' newPhysical newRep newUpCenter newUpRadius newDeckIndex hCandidate hNewLift
  obtain ⟨fNew,qNew,moveNew,hNewProfile,hNewMove,hMatch⟩ :=
    hCandidates ρ hρ eNew aNew cNew rNew newBad V' newPhysical newRep newUpCenter newUpRadius newDeckIndex
      hCandidate hNewLift
  refine ⟨fNew,qNew,moveNew,hNewProfile,hNewMove,?_⟩
  intro j
  obtain ⟨i,τ,z₀,r₀,hτ,hR₀,hz,hr,hUnif,hAgree,hPlateau,hOff₀,hOff₁,hCompact,hAE,hMass,hEnergy⟩ :=
    hMatch j
  let stage := fun n => sourceIndex (σ (ρ (τ n)))
  let z := fun n => (upRadius i (ρ (τ n)))⁻¹ • (newUpCenter j (τ n) - upCenter i (ρ (τ n)))
  let r := fun n => newUpRadius j (τ n) / upRadius i (ρ (τ n))
  let f := fun x => fOld (physical i) ((G (moveOld i)).symm x)
  let gNew := fun x => fNew ((G (moveNew j)).symm x)
  let oldHoles := (bad (physical i)).image (G (moveOld i))
  let newHoles := newBad.image (G (moveNew j))
  have hS₀ (n : ℕ) : 0 < upRadius i (ρ (τ n)) := hLift.2.2.2.1 i (ρ (τ n))
  have hS₁ (n : ℕ) : 0 < newUpRadius j (τ n) := hNewLift.2.2.2.1 j (τ n)
  have hR (n : ℕ) : 0 < r n := div_pos (hS₁ n) (hS₀ n)
  have hOldFin : Integrable (fOld (physical i)) (volume : Measure E4) ∧
      (∀ x, 0 ≤ fOld (physical i) x) := by
    obtain ⟨_,_,_,_,_,_,h⟩ := hOldProfile (physical i)
    exact ⟨h.2.2.2.2.1,h.2.2.2.2.2.1⟩
  have hNewFin : Integrable fNew (volume : Measure E4) ∧ (∀ x, 0 ≤ fNew x) := by
    obtain ⟨_,_,_,_,_,_,h⟩ := hNewProfile
    exact ⟨h.2.2.2.2.1,h.2.2.2.2.2.1⟩
  have hFi : Integrable f (volume : Measure E4) ∧ Integrable gNew (volume : Measure E4) :=
    ⟨(G (moveOld i)).symm.measurePreserving.integrable_comp_of_integrable hOldFin.1,
      (G (moveNew j)).symm.measurePreserving.integrable_comp_of_integrable hNewFin.1⟩
  have hFp : (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ gNew x) :=
    ⟨fun x => hOldFin.2 _, fun x => hNewFin.2 _⟩
  have hPlateauRead (R : ℝ) : ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
      (newUpCenter j (τ n) + newUpRadius j (τ n) • x) ∈ U :=
    (hPlateau R).mono (fun _ hn x hx => (hn x hx).1)
  have hAtom := actual_native_stage_field_supplies_its_own_affine_atomic_defect
    E (density ∘ stage) (raw ∘ stage) U
    (fun n => upCenter i (ρ (τ n))) (fun n => newUpCenter j (τ n))
    (fun n => upRadius i (ρ (τ n))) (fun n => newUpRadius j (τ n))
    z r z₀ r₀ f gNew oldHoles newHoles (hK.isBounded.subset (hUO.trans hOK)) hS₀ hS₁ hR hR₀ hz hr
    (fun n => (hCut (stage n)).2.1) (fun n => (hCut (stage n)).2.2.1)
    (fun n => (hCut (stage n)).2.2.2.2.2.trans (hBudget (stage n)))
    (fun n => (hCut (stage n)).2.2.2.2.1)
    hFi hFp hUnif hAgree hPlateauRead hOff₀ hOff₁
  exact ⟨i,τ,z₀,r₀,hτ,hR₀,hz,hr,hUnif,hAgree,hPlateau,hOff₀,hOff₁,hCompact,hAE,hMass,hEnergy,hAtom⟩

end KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects
