import KnotHolonomy.ProofExecution20261113.OriginalFullCurvatureSwitchesTheSignedCoulombRowsOnTheSameTwelveComponents
import KnotHolonomy.ProofExecution20261113.OriginalEachChosenCoulombSequenceSolvesTheSignedSystemOnItsActualAffineMetric

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalWeakCurvatureKeepsItsActualWeightedEnergy (actualWeakBallCurvatureEnergy)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)

open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)

open KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (fieldColor derivativeColor)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet)
open OriginalCoulombGaugeSuppliesItsActualLocalW16 (Graph6)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 1400000
set_option maxHeartbeats 36000000
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalNormalizedPhysicalGaugesFitEveryPrescribedOpenNeighborhood
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 1200000
set_option maxHeartbeats 30000000

open OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives
set_option maxHeartbeats 164000000
set_option maxRecDepth 52000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalGaugedTraceFamiliesSolveOneSignedSystemWithTheirActualProjectedInputs
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C signedPrincipal)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (Slots)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (forcingRead)
open scoped BoundedContinuousFunction
set_option maxHeartbeats 209000000
set_option maxRecDepth 70000
open OriginalFullCurvatureSwitchesTheSignedCoulombRowsOnTheSameTwelveComponents OriginalEachChosenCoulombSequenceSolvesTheSignedSystemOnItsActualAffineMetric

namespace KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombGaugesGiveBothSignedSystemsFromTheirSameFullCurvature

open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open private chart_reads from
  KnotHolonomy.ProofExecution20261113.OriginalEachChosenCoulombSequenceSolvesTheSignedSystemOnItsActualAffineMetric

set_option maxHeartbeats 1200000 in
/-- The full curvature representative comes from the very same row as
the gauge equation. Its dilation law is on the unweighted ball measure. -/
private theorem selected_curvature
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    {m : ℕ} {basisColor : OrthonormalBasis (Fin m) ℝ V}
    {X : Submodule ℝ (Jet 2)} {tr : BoundaryTrace 2 X} {δ C₀ E Q C₃ C₆ C_sec : ℝ}
    {ν ell : ℕ} {sgn₀ : ℝ} {c : E4} {K U : Set E4} {g : MetricField}
    {A : ℕ → Fin 4 → E4 → V} {J : ℕ → Fin 4 → Fin 4 → E4 → V}
    {L : E4 ≃L[ℝ] E4} {t : ℝ} {α : E4 ≃ₜ E4} {ρ : ℝ}
    {vs : ℕ → GaugeSecondJet} {Us : ℕ → E4 → SU2} {as_ : ℕ → Fin 4 → X}
    (hselected : SameSelectedPhysicalGauge m basisColor X tr δ C₀ E Q C₃ C₆ C_sec
      ν ell sgn₀ c K U g A J L t α ρ vs Us as_) :
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let VA := fun n (z : E4) (i : Fin 4) => ∑ k : Fin 4, P k i • A n k (α z)
    let VJ := fun n (z : E4) (i j : Fin 4) =>
      ∑ k : Fin 4, ∑ l : Fin 4, (P k i * P l j) • J n k l (α z)
    ∀ n, ∀ᵐ z ∂μ, ∀ i j,
      curvatureRow (fun k => (as_ n k).val.1 z) (fun k l => (as_ n l).val.2 k z) i j =
        actualAd (Us n z) (t ^ 2 • curvatureRow (VA n z) (VJ n z) i j) := by
  intro P VA VJ
  unfold SameSelectedPhysicalGauge at hselected
  have bounds := hselected.2.2.2.2.2.2.2.2.2
  refine Exists.elim bounds (fun M estimate => ?_)
  have densities := estimate.2.2
  refine Exists.elim densities (fun e energy => ?_)
  let ψ := fun z : E4 => L.symm c + t • z
  have hα : ⇑α = fun z => L (ψ z) := energy.2.1
  have reads := chart_reads L α ψ P g A J (fun z => congrFun hα z)
  let A₀ := fun (n : ℕ) (i : Fin 4) (y : E4) =>
    ∑ k : Fin 4, P k i • A n k (L y)
  let J₀ := fun (n : ℕ) (i j : Fin 4) (y : E4) =>
    ∑ k : Fin 4, ∑ l : Fin 4, (P k i * P l j) • J n k l (L y)
  let F₀ := fun n y =>
    curvatureRow (fun i => A₀ n i y) (fun i j => J₀ n i j y)
  have hA : ∀ n z, VA n z = fun i => A₀ n i (ψ z) := reads.2.1
  have hJ : ∀ n z, VJ n z = fun i j => J₀ n i j (ψ z) := reads.2.2
  have hF (n : ℕ) (z : E4) :
      curvatureRow (VA n z) (VJ n z) = F₀ n (ψ z) := by
    rw [hA n z, hJ n z]
  have stage := energy.2.2.2.2.2.2.2
  have geometry := stage.2.2.2.2
  refine Exists.elim geometry (fun g' restG => ?_)
  refine Exists.elim restG (fun G restD => ?_)
  refine Exists.elim restD (fun d restN => ?_)
  refine Exists.elim restN (fun N localData => ?_)
  have families := localData.2.2.2.2.2
  refine Exists.elim families (fun Axs restF => ?_)
  refine Exists.elim restF (fun Fs restFour => ?_)
  refine Exists.elim restFour (fun as₄ rowsAndTransfer => ?_)
  intro n
  have row := rowsAndTransfer.1 n
  have scale : ∀ i j, (fun z : E4 => Fs n i j z) =ᵐ[μ]
      fun z => t ^ 2 • F₀ n (ψ z) i j := row.2.2.1
  have allScale : ∀ᵐ z ∂μ, ∀ i j, Fs n i j z = t ^ 2 • F₀ n (ψ z) i j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => scale i j
  have gauge := row.2.2.2.2
  have boundary := gauge.2.2.2.2.2
  have adjoint : ∀ᵐ z ∂μ, ∀ i j,
      curvatureRow (fun k => (as_ n k).val.1 z) (fun k l => (as_ n l).val.2 k z) i j =
        actualAd (Us n z) (Fs n i j z) := boundary.2.2.2.2.2.1
  filter_upwards [allScale, adjoint] with z hz hu
  intro i j
  rw [hu i j, hz i j, hF n z]

set_option maxHeartbeats 1200000 in
/-- The factor two in the three forcing rows cancels the half multiplying
the full pair. Keep the same dilation on both terms of the adjoint. -/
private theorem pair_forcing (u : SU2) (t ε : ℝ) (x y : V) :
    (2 : ℝ) • actualAd u (t ^ 2 • (ε • x + ((1 - ε) / 2) • y)) =
      ε • ((2 : ℝ) • actualAd u (t ^ 2 • x)) +
      (1 - ε) • actualAd u (t ^ 2 • y) := by
  simp only [map_add, map_smul, smul_add]
  simp only [smul_smul]
  have fst : (2 : ℝ) * (t ^ 2 * ε) = ε * (2 * t ^ 2) := by ring
  have snd : (2 : ℝ) * (t ^ 2 * ((1 - ε) / 2)) = (1 - ε) * t ^ 2 := by ring
  rw [fst, snd]

set_option maxHeartbeats 1200000 in
/-- Read the signed forcing on the same three pairs and keep the trace
slot zero. The equality of full rows is used only at the chosen point. -/
private theorem forcing_switch (b : OrthonormalBasis (Fin 3) ℝ V)
    (u : SU2) (t ε : ℝ) (Y F : PairValues) (H : Fin 4 → Fin 4 → V)
    (hH : ∀ p, H (pairFirst p) (pairSecond p) = actualAd u (t ^ 2 • F p))
    (D : C →L[ℝ] C) :
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let cut := fun F : Fin 4 → Fin 4 → V =>
      enc (fun a => Fin.cases (0 : V) (fun r =>
        F (pairFirst (_root_.KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows.firstPairs r)) (pairSecond (_root_.KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows.firstPairs r))) a)
    let R := fun Z : PairValues => enc (fun i => (if i = 0 then (-1 : ℝ) else 1) •
      forcingRead (fun p => actualAd u (t ^ 2 • Z p)) i)
    (∀ v : Fin 4 → V, D (enc v) =
      enc (fun i => if i = 0 then v i else ε • v i)) →
    R (fun p => ε • Y p + ((1 - ε) / 2) • F p) =
      D (R Y) + (1 - ε) • cut H := by
  intro enc cut R hD
  let row := fun (Z : PairValues) (i : Fin 4) => (if i = 0 then (-1 : ℝ) else 1) •
    forcingRead (fun p => actualAd u (t ^ 2 • Z p)) i
  let Z : PairValues := fun p => ε • Y p + ((1 - ε) / 2) • F p
  let W : Fin 4 → V := fun i => if i = 0 then row Y i else ε • row Y i
  let Q : Fin 4 → V := fun a => Fin.cases (0 : V) (fun r =>
    H (pairFirst (_root_.KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows.firstPairs r)) (pairSecond (_root_.KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows.firstPairs r))) a
  have split (i : Fin 4) : row Z i = W i + (1 - ε) • Q i := by
    refine Fin.cases ?_ (fun r => ?_) i
    · simp only [row, W, Q, forcingRead, Fin.cases_zero, ite_true, smul_zero, add_zero]
    · simp only [W, Q, row, forcingRead, Fin.cases_succ, Fin.succ_ne_zero,
        ite_false, one_smul]
      rw [hH (_root_.KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows.firstPairs r)]
      exact pair_forcing u t ε (Y (_root_.KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows.firstPairs r)) (F (_root_.KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows.firstPairs r))
  change enc (row Z) = D (enc (row Y)) + (1 - ε) • enc Q
  rw [hD (row Y)]
  apply PiLp.ext
  intro p
  change colorRead b p.1 (row Z p.2) =
    colorRead b p.1 (W p.2) + (1 - ε) • colorRead b p.1 (Q p.2)
  rw [split p.2, map_add, map_smul]

set_option maxHeartbeats 1200000 in
/-- Compose in the output variable only. The two copies of C in the
bilinear term remain the original input and its second argument. -/
private theorem changed_coefficients (D : C →L[ℝ] C) (S : C →L[ℝ] C →L[ℝ] C)
    (B : E4 → C →L[ℝ] C) (T : E4 → C →L[ℝ] C →L[ℝ] C)
    (hB : ContDiffOn ℝ ∞ B Ball) (hT : ContDiffOn ℝ ∞ T Ball) :
    ∃ (B' : E4 → C →L[ℝ] C) (T' : E4 → C →L[ℝ] C →L[ℝ] C),
      ContDiffOn ℝ ∞ B' Ball ∧ ContDiffOn ℝ ∞ T' Ball ∧
      (∀ z x, B' z x = D (B z x)) ∧
      ∀ z x y, T' z x y = D (T z x y) + S x y := by
  let post : (C →L[ℝ] C) →L[ℝ] (C →L[ℝ] C) :=
    ContinuousLinearMap.compL ℝ C C C D
  let post₂ : (C →L[ℝ] C →L[ℝ] C) →L[ℝ] (C →L[ℝ] C →L[ℝ] C) :=
    ContinuousLinearMap.compL ℝ C (C →L[ℝ] C) (C →L[ℝ] C) post
  have smoothPost (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (L : X →L[ℝ] Y) (A : E4 → X) (hA : ContDiffOn ℝ ∞ A Ball) :
      ContDiffOn ℝ ∞ (fun z => L (A z)) Ball ∧
        ∀ y : Y, ContDiffOn ℝ ∞ (fun z => L (A z) + y) Ball := by
    have hs : ContDiffOn ℝ ∞ (fun z => L (A z)) Ball :=
      L.contDiff.comp_contDiffOn hA
    exact ⟨hs, fun y => hs.add contDiffOn_const⟩
  have linear := smoothPost (C →L[ℝ] C) (C →L[ℝ] C) post B hB
  have quadratic := smoothPost (C →L[ℝ] C →L[ℝ] C) (C →L[ℝ] C →L[ℝ] C) post₂ T hT
  refine ⟨fun z => post (B z), fun z => post₂ (T z) + S,
    linear.1, quadratic.2 S, ?_, ?_⟩
  · intro z x
    rfl
  · intro z x y
    rfl

set_option maxHeartbeats 1200000 in
/-- Group the curvature contribution with the forcing, leaving the
bracket correction entirely in the quadratic coefficient. -/
private theorem collect_terms (D : C →L[ℝ] C) (ε : ℝ)
    (r s f x y q : C) (hs : s = D r + (1 - ε) • f) :
    D (r + x + y) + (1 - ε) • f + q = s + D x + (D y + q) := by
  rw [map_add, map_add, hs]
  abel

set_option maxHeartbeats 2600000 in
theorem the_same_chosen_physical_gauges_solve_each_signed_system_with_the_corresponding_rescaled_curvature :
  ∀ [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C₀ E Q C₃ C₆ C_sec : ℝ)
    (ν ell : ℕ) (sgn₀ : ℝ) (c : E4) (K U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (ρ : ℝ)
    (vs : ℕ → GaugeSecondJet) (Us : ℕ → E4 → SU2) (as_ : ℕ → Fin 4 → X)
    (b : OrthonormalBasis (Fin 3) ℝ V) (ε : ℝ),
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let h := fun z => Pᵀ * (g (α z) * P)
    let VA := fun n (z : E4) (i : Fin 4) => ∑ k : Fin 4, P k i • A n k (α z)
    let VJ := fun n (z : E4) (i j : Fin 4) =>
      ∑ k : Fin 4, ∑ l : Fin 4, (P k i * P l j) • J n k l (α z)
    let F := fun n z => nativePairRead (curvatureRow (VA n z) (VJ n z))
    let ξ := fun n z p => t ^ 2 •
      (ε • positiveProjectedPair (h z) (F n z) p + ((1 - ε) / 2) • F n z p)
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let R := fun n z => enc (fun i => (if i = 0 then (-1 : ℝ) else 1) •
      forcingRead (fun p => actualAd (Us n z) (ξ n z p)) i)
    let a := fun n z => enc (fun i => (as_ n i).val.1 z)
    let da := fun n j z => enc (fun i => (as_ n i).val.2 j z)
    actualTraceGraph X tr →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J L t α ρ vs Us as_ →
    ∃ (B : E4 → C →L[ℝ] C) (T : E4 → C →L[ℝ] C →L[ℝ] C),
      ContDiffOn ℝ ∞ B Ball ∧ ContDiffOn ℝ ∞ T Ball ∧
      ∀ O : Set E4, O ⊆ Ball →
      let muO := (volume : Measure E4).restrict O
      ∃ v : ℕ → Slots O, ∀ n, OrderedWeakJets O 1 (v n) ∧
        ((fun z => v n [] z) =ᵐ[muO] a n) ∧
        (∀ j, (fun z => v n [j] z) =ᵐ[muO] da n j) ∧
        ((fun z => ∑ j : Fin 4, signedPrincipal (h z) ε j (v n [j] z)) =ᵐ[muO]
          fun z => R n z + B z (v n [] z) + T z (v n [] z) (v n [] z)) := by
  intro _ _ m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
    L t α ρ vs Us as_ b ε P h VA VJ F ξ enc R a da htr hselected
  have full := selected_curvature hselected
  obtain ⟨B, T, hB, hT, windows⟩ :=
    the_chosen_original_gauges_solve_the_signed_system_with_their_exact_rescaled_projection_and_weak_derivatives
      m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
      L t α ρ vs Us as_ b htr hselected
  obtain ⟨D, S, hD, principal⟩ :=
    the_full_curvature_and_the_original_bracket_change_the_principal_sign_without_changing_the_trace b ε
  obtain ⟨B', T', smoothB, smoothT, applyB, applyT⟩ :=
    changed_coefficients D S B T hB hT
  refine ⟨B', T', smoothB, smoothT, ?_⟩
  intro O hO muO
  obtain ⟨v, hv⟩ := windows O hO
  refine ⟨v, ?_⟩
  intro n
  have hn := hv n
  have zero : (fun z => v n [] z) =ᵐ[muO] a n := hn.2.1
  have one : ∀ j, (fun z => v n [j] z) =ᵐ[muO] da n j := hn.2.2.1
  refine ⟨hn.1, zero, one, ?_⟩
  let Y : E4 → PairValues := fun z => positiveProjectedPair (h z) (F n z)
  let R₁ := fun z => enc (fun i => (if i = 0 then (-1 : ℝ) else 1) •
    forcingRead (fun p => actualAd (Us n z) (t ^ 2 • Y z p)) i)
  have positive :
      (fun z => ∑ j : Fin 4, signedPrincipal (h z) 1 j (v n [j] z)) =ᵐ[muO]
        fun z => R₁ z + B z (v n [] z) + T z (v n [] z) (v n [] z) :=
    hn.2.2.2
  let w := fun (z : E4) i => (as_ n i).val.1 z
  let W := fun (z : E4) j i => (as_ n i).val.2 j z
  have hfull : ∀ᵐ z ∂muO, ∀ i j,
      curvatureRow (w z) (W z) i j =
        actualAd (Us n z) (t ^ 2 • curvatureRow (VA n z) (VJ n z) i j) :=
    ae_restrict_of_ae_restrict_of_subset hO (full n)
  have first : ∀ᵐ z ∂muO, ∀ j, v n [j] z = enc (W z j) :=
    ae_all_iff.mpr fun j => one j
  filter_upwards [zero, first, positive, hfull] with z hz hj hp hf
  let x := v n [] z
  let H := curvatureRow (w z) (W z)
  let cut := fun G : Fin 4 → Fin 4 → V =>
    enc (fun i => Fin.cases (0 : V) (fun r =>
      G (pairFirst (_root_.KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows.firstPairs r)) (pairSecond (_root_.KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows.firstPairs r))) i)
  have pairs : ∀ p, H (pairFirst p) (pairSecond p) =
      actualAd (Us n z) (t ^ 2 • F n z p) :=
    fun p => hf (pairFirst p) (pairSecond p)
  have rhs : R n z = D (R₁ z) + (1 - ε) • cut H :=
    forcing_switch b (Us n z) t ε (Y z) (F n z) H pairs D hD
  let sumAt := fun (s : ℝ) (Z : Fin 4 → C) =>
    ∑ j : Fin 4, signedPrincipal (h z) s j (Z j)
  let Z := fun j => v n [j] z
  have hZ : Z = fun j => enc (W z j) := funext hj
  have hx : x = enc (w z) := hz
  have signed : sumAt ε Z =
      D (sumAt 1 Z) + (1 - ε) • cut H + S x x := by
    rw [hZ, hx]
    exact principal (h z) (w z) (W z)
  have source : sumAt 1 Z = R₁ z + B z x + T z x x := hp
  change sumAt ε Z = R n z + B' z x + T' z x x
  rw [signed, source, applyB z x, applyT z x x]
  exact collect_terms D ε (R₁ z) (R n z) (cut H) (B z x) (T z x x) (S x x) rhs

end KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombGaugesGiveBothSignedSystemsFromTheirSameFullCurvature
