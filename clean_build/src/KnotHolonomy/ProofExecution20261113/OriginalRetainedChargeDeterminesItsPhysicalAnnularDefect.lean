import KnotHolonomy.ProofExecution20261113.OriginalEveryPositiveInteriorAtomHasItsActualQuantizedDescendant
import KnotHolonomy.ProofExecution20261113.OriginalRetainedQuantumIsChargedToItsOwnParentAtom
import KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure
import KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalEnergyHasItsJointFirstHitPrefixDiagonal
import KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 36000000

namespace KnotHolonomy.ProofExecution20261113.OriginalRetainedChargeDeterminesItsPhysicalAnnularDefect

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (NativeCoulombLimit NativeCoulombLimitOf)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart
  (B2904Index B2904K B2904O B2904P B2904LimitMass)
open OriginalThresholdChildHasItsActualNativeOverlap
  (B2907OriginalChildChartData B2907AbsoluteStage B2907Overlap B2907Transition)
open OriginalThresholdChildHasItsActualCovariantCurvatureOverlap
open OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure
open OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
open OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas (B2903ActualCountableChildStages B2903SameChildCompactWindows)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound (ActualB2150NativeProjectedEnvelope)
open OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit (actualLargeWeakLogInverseDilation)
open private d231_closed_eventual_upper d231_finite_open_eventual_lower from
  KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect
open OriginalRetainedChildHasItsSameQuantizedSignedCharge
open OriginalThresholdChildHasItsSameInvertedPhysicalExterior
open OriginalInvertedBubbleHasItsActualVanishingOuterChernPeriod (actualInvertedPotential)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead actualAd)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)
open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalThresholdChildHasItsActualGlobalPhysicalFrame
  (B2924PhysicalDomain B2924PhysicalPotential B2924PhysicalCurvature B2924PhysicalTransition B2924PhysicalEnergyDensity)
open OriginalPhysicalSpherePullbackHasItsActualNonabelianCurvature
  (actualNativePulledOneForm the_same_physical_sphere_pullback_has_its_actual_nonabelian_curvature_and_energy_rhs)
open OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges (actualRoundCurvatureMass)
open OriginalPhysicalLogNeckHasItsActualGoodSpherePeriodsAndCaps (SameGoodSphereHasItsWeakActualPeriod)

open OriginalRetainedQuantumIsChargedToItsOwnParentAtom
open OriginalEveryPositiveInteriorAtomHasItsActualQuantizedDescendant
open OriginalPhysicalEnergyHasItsJointFirstHitPrefixDiagonal (a_strict_physical_cutoff_works_for_all_later_times)

def physicalRemainderSet (c : B2895NativeRetainedChildParameters) (p : E4)
    (n : ℕ) (u R : ℝ) : Set E4 :=
  Metric.closedBall p u \ c.parentChart n '' Metric.closedBall (0 : E4) R

def physicalRemainder (pad : ℕ → FiniteMeasure E4) (c : B2895NativeRetainedChildParameters)
    (p : E4) (n : ℕ) (u R : ℝ) : ℝ :=
  ((pad (c.parentAt n) : Measure E4) (physicalRemainderSet c p n u R)).toReal

def twoEndsVanish (pad : ℕ → FiniteMeasure E4) (c : B2895NativeRetainedChildParameters)
    (p : E4) (seq : ℕ → ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
    ∀ᶠ n in atTop, ∀ u R : ℝ, 0 < u → u ≤ a → B ≤ R →
      physicalRemainder pad c p (seq n) u R ≤ η

def physicalAnnularLaw (j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
    (raw : ℕ → E4 → ℝ) (pad : ℕ → FiniteMeasure E4) (Kwin U : Set E4)
    (c : B2895NativeRetainedChildParameters) (p : E4) (seq : ℕ → ℕ) (Δ : ℝ) : Prop :=
  let N := fun n => physicalRemainder pad c p (seq n)
  let φ := fun n x => Y (c.parentAt (seq n)) + s (c.parentAt (seq n)) • (x : E4)
  (∀ ε : ℕ → ℝ, (∀ l, 0 < ε l) → Tendsto ε atTop (𝓝 0) →
    ∃ r R : ℕ → ℝ, ∃ τ : ℕ → ℕ,
      StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ l, 0 < r l ∧ r l ≤ ε l ∧ 0 < R l ∧ (l : ℝ) ≤ R l) ∧
      Tendsto R atTop atTop ∧ StrictMono τ ∧
      ∀ l n, τ l ≤ n → ∀ u v : ℝ, r l/2 ≤ u → u ≤ r l → R l ≤ v → v ≤ 2 * R l →
        let D := physicalRemainderSet c p (seq n) u v
        c.parentChart (seq n) '' Metric.closedBall (0 : E4) v ⊆ Metric.closedBall p u ∧
        Metric.closedBall p u ⊆ Kwin ∧ MeasurableSet D ∧ φ n '' D ⊆ U ∧
        N n u v = (∫ x in φ n '' D, raw (j (c.parentAt (seq n))) x) ∧
        |N n u v - Δ| ≤ ε l) ∧
  (∀ η : ℝ, 0 < η → ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
    ∀ᶠ n in atTop, ∀ u R : ℝ, 0 < u → u ≤ a → B ≤ R → N n u R ≤ Δ + η) ∧
  (∀ u R : ℕ → ℝ, (∀ n, 0 < u n) → Tendsto u atTop (𝓝 0) → Tendsto R atTop atTop →
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, N n (u n) (R n) ≤ Δ + η) ∧
  (twoEndsVanish pad c p seq ↔ Δ = 0)

def physicalRetainedWithTail
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (δ E Q C₃ C₆ Csec M E₀ : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (source j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
    (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4) (p : E4) (margin : ℝ)
    (c : B2895NativeRetainedChildParameters) (t : ℕ → ℕ) (ν : Measure E4) (k : ℤ)
    (tail : (ℕ → ℕ) → Prop) : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let row := source ∘ c.physicalRow j
  let y := c.center Y s
  let ρ := c.scale s
  ∃ d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ,
  ∃ C : Finset B2904Index, C.Nonempty ∧
    B2904P ⊆ ⋃ i ∈ C, Metric.ball (d.z i) (1/64) ∧
    ∃ (i j₁ : B2904Index) (x : E4) (η : ℝ)
      (r q : ℕ → ℕ) (startC : B2904Index → ℕ)
      (G : B2904Index → NativeCoulombLimit B2904K m),
    let absolute := fun n => t (r (q n)) + C.sup d.N
    i ∈ C ∧ j₁ ≠ i ∧ d.z j₁ ≠ d.z i ∧ 0 < η ∧ Metric.closedBall x η ⊆ B2907Overlap d.z i j₁ ∧
        StrictMono r ∧ StrictMono q ∧ startC i = 0 ∧
        c.retainedMass/(C.card : ℝ) ≤ B2904LimitMass b (G i) ∧ 0 < B2904LimitMass b (G i) ∧
        B2909SameNativeRelativeCurvatureLimit b d.z d.N absolute d.stage startC G ∧
        ((fun p => coordinateTwoSquare (actualCommonLimitCurvature b (G i) p)) =ᵐ[
          (volume : Measure E4).restrict (B2907Overlap d.z i j₁)]
          fun p => coordinateTwoSquare
            (actualCommonLimitCurvature b (G j₁) (B2907Transition d.z i j₁ p))) ∧
  ∃ (a : ℕ → ℕ) (L : B2904Index → NativeCoulombLimit B2904K m)
    (H : B2904Index × B2904Index → E4 → Matrix2)
    (DH : B2904Index × B2904Index → Fin 4 → E4 → Matrix2),
  StrictMono a ∧
  (∀ i, (L i).value = (G i).value ∧ (L i).jet = (G i).jet) ∧
  (∀ i n, d.N i ≤ absolute (a (startC i+n))) ∧
  (∀ i, NativeCoulombLimitOf B2904O B2904P b
    (fun n => B2907AbsoluteStage d.N absolute d.stage i (a (startC i+n))) (L i)) ∧
  (∀ i x, actualCommonLimitCurvature b (L i) x = actualCommonLimitCurvature b (G i) x) ∧
  (∀ i j k x, x ∈ B2907Overlap d.z i j → derivativeRow (H (i,j)) k x = DH (i,j) k x) ∧
  B2909CurvatureDescent b d.z G H ∧
  ν Set.univ ≤ ENNReal.ofReal E₀ ∧ ν Set.univ < ⊤ ∧
  ν (B2916ProtectedBaseSet (d.z i)) = ENNReal.ofReal (B2904LimitMass b (G i)) ∧
  0 < ν (B2916ProtectedBaseSet (d.z i)) ∧
  (∀ i, ν.restrict (B2916ProtectedBaseSet (d.z i)) =
    (B2916ActualLimitChartMeasure b (d.z i) (G i)).restrict (B2916ProtectedBaseSet (d.z i))) ∧
  (∀ i D, MeasurableSet D → D ⊆ B2916ProtectedBaseSet (d.z i) →
    Tendsto (fun n => B2916OriginalRescaledPhysicalMeasure e row y ρ (absolute (a n)) D)
      atTop (𝓝 (ν D))) ∧
  ∃ (indexAt : E4 → B2904Index) (Gu : B2904Index → E4 → SU2)
    (Av : Fin 4 → E4 → V) (Fglobal : E4 → Fin 4 → Fin 4 → V),
  let Uphys := B2924PhysicalDomain d.z
  let B := B2924PhysicalPotential b d.z L
  let F := B2924PhysicalCurvature b d.z L
  let Am := fun k x => matrixRead (Av k x)
  let Fm := nativeMatrixCurvature Am (fun j k => derivativeRow (Am k) j)
  let fE := fun p => coordinateTwoSquare (Fglobal p)
  (∀ p, p ∈ Uphys (indexAt p)) ∧ Gu (indexAt 0) 0 = 1 ∧
  (∀ i, ContDiffOn ℝ ∞ (fun p => (Gu i p : Matrix2)) (Uphys i)) ∧
  (∀ i j p, p ∈ Uphys i → p ∈ Uphys j →
    (Gu i p : Matrix2) = B2924PhysicalTransition d.z H i j p * (Gu j p : Matrix2)) ∧
  (∀ k, ContDiff ℝ ∞ (Av k)) ∧
  (∀ i p, p ∈ Uphys i → ∀ k,
    Am k p = (↑((Gu i p)⁻¹ : SU2) : Matrix2) *
      (B i k p * (Gu i p : Matrix2) + derivativeRow (fun q => (Gu i q : Matrix2)) k p)) ∧
  (∀ i p, p ∈ Uphys i → ∀ k l, Fglobal p k l = actualAd ((Gu i p)⁻¹) (F i p k l)) ∧
  (∀ p, (∀ k l, matrixRead (Fglobal p k l) = Fm k l p ∧ Fglobal p k l = -Fglobal p l k) ∧
    ∀ q : Fin 6, Fglobal p (pairFirst q) (pairSecond q) +
      Fglobal p (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
  (∀ i p, p ∈ Uphys i → fE p = B2924PhysicalEnergyDensity b d.z L i p) ∧
  Continuous fE ∧ Integrable fE (volume : Measure E4) ∧
  ν = (volume : Measure E4).withDensity (fun p => ENNReal.ofReal (fE p)) ∧
  (∫ p, fE p) = (ν Set.univ).toReal ∧
  0 < (∫ p, fE p) ∧ (∫ p, fE p) ≤ E₀ ∧
  (∃ p ∈ Uphys i, ∃ k l, Fm k l p ≠ 0) ∧
  B2929ActualFixedInvertedFrame b d.z L H Gu Av Fglobal indexAt ν E₀ ∧
  B2932SameInvertedQuantizedCharge Av Fglobal ν E₀ ∧
  (∀ upper : ℝ, 0 < upper →
   ∃ r₀ r₁ η₀ η₁ C₀ : ℝ,
    0 < r₁ ∧ r₁ < r₀ ∧ r₀ < upper ∧
    0 < η₀ ∧ 0 < η₁ ∧ 0 < C₀ ∧ k < 0 ∧
    (ν Set.univ).toReal / (4 * Real.pi ^ 2) = -(k : ℝ) ∧
    SameGoodSphereHasItsWeakActualPeriod 0 r₀ (actualInvertedPotential Av) k η₀ C₀ ∧
    SameGoodSphereHasItsWeakActualPeriod 0 r₁ (actualInvertedPotential Av) k η₁ C₀ ∧
    actualRoundCurvatureMass (actualNativePulledOneForm 0 r₀ (actualInvertedPotential Av)) ≤ ENNReal.ofReal (576 * η₀) ∧
    actualRoundCurvatureMass (actualNativePulledOneForm 0 r₁ (actualInvertedPotential Av)) ≤ ENNReal.ofReal (576 * η₁) ) ∧
  let seq := fun n => absolute (a n)
  let pre := fun n => B2916OriginalRescaledPhysicalMeasure e row y ρ (seq n)
  StrictMono seq ∧ StrictMono (c.physicalRow j ∘ seq) ∧
  Tendsto (pad ∘ c.parentAt ∘ seq) atTop (𝓝 Lpad) ∧
  tail seq ∧
  ∀ I : Finset B2904Index,
    let B := ⋃ l ∈ I, B2916ProtectedBaseSet (d.z l)
    Tendsto (fun n => pre n B) atTop (𝓝 (ν B)) ∧
    ν B ≤ (Lpad : Measure E4) {p} ∧
    ∀ a₀ : ℝ, 0 < a₀ → a₀ ≤ margin →
      ∀ᶠ n in atTop,
        c.parentChart (seq n) '' B ⊆ Metric.closedBall p a₀ ∧
        pre n B ≤ (pad (c.parentAt (seq n)) : Measure E4) (Metric.closedBall p a₀)

theorem the_original_chart_test_preserves_the_exact_mass
    (c : B2895NativeRetainedChildParameters) (e : ℕ → E4 → ℝ) (source j : ℕ → ℕ)
    (Y : ℕ → E4) (s : ℕ → ℝ) (physical : ℕ → Measure E4)
    (pad : ℕ → FiniteMeasure E4) (Kwin : Set E4) (n : ℕ) (B : Set E4)
    (hB : MeasurableSet B) (hs : 0 < s (c.parentAt n))
    (hpos : 0 < c.scale s n)
    (hc : c.chart Y s n =
      (fun y : E4 => Y (c.parentAt n) + s (c.parentAt n) • y) ∘ c.parentChart n)
    (hPhys : physical (c.parentAt n) = (volume : Measure E4).withDensity
      (fun x => ENNReal.ofReal (e (source (j (c.parentAt n))) x)))
    (hPad : (pad (c.parentAt n) : Measure E4) =
      (Measure.map (actualLargeWeakLogInverseDilation (Y (c.parentAt n)) (s (c.parentAt n)))
        (physical (c.parentAt n))).restrict Kwin)
    (hScale : 0 < c.inheritedScales n) (hmI : MeasurableSet (c.parentChart n '' B))
    (hK : c.parentChart n '' B ⊆ Kwin) :
    B2916OriginalRescaledPhysicalMeasure e (source ∘ c.physicalRow j) (c.center Y s)
      (c.scale s) n B = (pad (c.parentAt n) : Measure E4) (c.parentChart n '' B) := by
  let f := actualLargeWeakLogInverseDilation (c.center Y s n) (c.scale s n)
  let g := actualLargeWeakLogInverseDilation (Y (c.parentAt n)) (s (c.parentAt n))
  have hm (z : E4) (a : ℝ) : Measurable (actualLargeWeakLogInverseDilation z a) := by
    change Measurable (fun x : E4 => a⁻¹ • (x-z))
    have ha : Continuous (fun _ : E4 => a⁻¹) := continuous_const
    have hz : Continuous (fun _ : E4 => z) := continuous_const
    exact (ha.smul (continuous_id.sub hz)).measurable
  have hleft : B2916OriginalRescaledPhysicalMeasure e (source ∘ c.physicalRow j)
      (c.center Y s) (c.scale s) n B = (Measure.map f (physical (c.parentAt n))) B := by
    rw [hPhys]
    rfl
  rw [hleft,hPad,Measure.restrict_apply hmI,Set.inter_eq_self_of_subset_left hK,
    Measure.map_apply (hm _ _) hB,Measure.map_apply (hm _ _) hmI]
  have hInject : Function.Injective (c.parentChart n) := by
    intro a b hab
    change c.inheritedCenters n + (8 * c.inheritedScales n) • a =
      c.inheritedCenters n + (8 * c.inheritedScales n) • b at hab
    have h' := congrArg (fun x : E4 => (8 * c.inheritedScales n)⁻¹ • x) (add_left_cancel hab)
    change (8 * c.inheritedScales n)⁻¹ • ((8 * c.inheritedScales n) • a) =
      (8 * c.inheritedScales n)⁻¹ • ((8 * c.inheritedScales n) • b) at h'
    rw [smul_smul,smul_smul,inv_mul_cancel₀ (by positivity : (8 * c.inheritedScales n) ≠ 0),
      one_smul,one_smul] at h'
    exact h'
  apply congrArg (physical (c.parentAt n))
  ext x
  have h1 : c.chart Y s n (f x) = x := by
    change c.center Y s n + c.scale s n • ((c.scale s n)⁻¹ • (x - c.center Y s n)) = x
    rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]
    abel
  rw [hc] at h1
  have h2 : g x = c.parentChart n (f x) := by
    conv_lhs => rw [← h1]
    change (s (c.parentAt n))⁻¹ • (Y (c.parentAt n) +
      s (c.parentAt n) • c.parentChart n (f x) - Y (c.parentAt n)) = _
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
  change f x ∈ B ↔ g x ∈ c.parentChart n '' B
  rw [h2]
  constructor
  · exact fun hx => ⟨_,hx,rfl⟩
  · rintro ⟨a,ha,h⟩
    exact hInject h ▸ ha

theorem the_closed_rescaled_ball_is_a_finite_original_test
    (z : B2904Index → E4) (pre : ℕ → Measure E4) (ν : Measure E4)
    (a : ℕ → Measure E4) (c : B2895NativeRetainedChildParameters)
    (seq : ℕ → ℕ) (p : E4) (d : ℝ)
    (hC : ∀ x : E4, ∃ i, x ∈ Metric.ball (z i) (1/64))
    (hTest : ∀ i D, MeasurableSet D → D ⊆ B2916ProtectedBaseSet (z i) →
      Tendsto (fun n => pre n D) atTop (𝓝 (ν D)))
    (hseq : StrictMono seq) (hn : Tendsto c.inheritedCenters atTop (𝓝 p))
    (hs : Tendsto c.inheritedScales atTop (𝓝 0))
    (hEq : ∀ n D, MeasurableSet D → MeasurableSet (c.parentChart (seq n) '' D) →
      c.parentChart (seq n) '' D ⊆ Metric.closedBall p d →
      pre n D = a n (c.parentChart (seq n) '' D))
    (hd : 0 < d) (hFin : ν Set.univ < ⊤) (v : ℝ) :
    let D := Metric.closedBall (0 : E4) v
    let B := fun n => c.parentChart (seq n) '' D
    Tendsto (fun n => (a n (B n)).toReal) atTop (𝓝 ((ν D).toReal)) ∧
    ∀ u : ℝ, 0 < u → ∀ᶠ n in atTop, B n ⊆ Metric.closedBall p u := by
  classical
  intro D B
  let U := fun i => Metric.ball (z i) (1/64)
  let C := fun i => B2916ProtectedBaseSet (z i)
  have hcv : D ⊆ ⋃ i, U i := by
    intro x _
    exact Set.mem_iUnion.mpr (hC x)
  obtain ⟨I,hI⟩ := (isCompact_closedBall (0 : E4) v).elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) hcv
  have hsub : D ⊆ ⋃ i ∈ I, C i := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hI hx)
    obtain ⟨hiI,hx'⟩ := Set.mem_iUnion.mp hi
    refine Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hiI,?_⟩⟩
    dsimp only [C]
    rw [the_actual_closed_native_test_chart_has_its_protected_base_ball]
    exact Metric.ball_subset_closedBall hx'
  have hm (i : B2904Index) : MeasurableSet (C i) := by
    dsimp only [C]
    rw [the_actual_closed_native_test_chart_has_its_protected_base_ball]
    exact Metric.isClosed_closedBall.measurableSet
  have hsmall (u : ℝ) (hu : 0 < u) : ∀ᶠ n in atTop, B n ⊆ Metric.closedBall p u := by
    filter_upwards [hseq.tendsto_atTop.eventually
      (finite_chart_images_shrink_to_parent c z I p u hn hs hu)] with n h
    exact (Set.image_mono hsub).trans h
  have hD : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  have hlim := every_borel_subset_of_a_finite_test C pre ν hm hTest I D hD hsub
  have htop := (lt_of_le_of_lt (measure_mono (μ := ν) (Set.subset_univ D)) hFin).ne
  have ha : Tendsto (fun n => a n (B n)) atTop (𝓝 (ν D)) := by
    apply hlim.congr'
    filter_upwards [hsmall d hd] with n h
    have hc : Continuous (c.parentChart (seq n)) :=
      by
        have hz : Continuous (fun _ : E4 => c.inheritedCenters (seq n)) := continuous_const
        have ha : Continuous (fun _ : E4 => 8 * c.inheritedScales (seq n)) := continuous_const
        have ht := hz.add (ha.smul continuous_id)
        exact ht
    exact hEq n D hD ((isCompact_closedBall _ _).image hc).isClosed.measurableSet h
  exact ⟨(ENNReal.tendsto_toReal htop).comp ha,hsmall⟩

theorem outer_and_inner_radii_exhaust_the_original_masses
    (Λ : FiniteMeasure E4) (p : E4) (d : ℝ) (ν : Measure E4)
    (hd : 0 < d) (hFin : ν Set.univ < ⊤) (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) :
    let Aₚ := ((Λ : Measure E4) {p}).toReal
    ∃ r R : ℕ → ℝ, StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧ Tendsto R atTop atTop ∧
      ∀ l, 0 < r l ∧ r l ≤ ε l ∧ 0 < R l ∧ (l : ℝ) ≤ R l ∧ r l ≤ d ∧
      (Λ : Measure E4) (Metric.closedBall p (r l)) < ENNReal.ofReal (Aₚ + ε l / 2) ∧
      (ν Set.univ).toReal - ε l / 2 < (ν (Metric.closedBall (0 : E4) (R l))).toReal := by
  intro Aₚ
  let ρ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hρ : Tendsto ρ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsρ : StrictAnti ρ := by
    intro i j hij
    apply one_div_lt_one_div_of_lt (by positivity)
    gcongr
  let D := fun n : ℕ => Metric.closedBall (0 : E4) (n : ℝ)
  have hm : Monotone D := fun _ _ hi =>
    Metric.closedBall_subset_closedBall (by exact_mod_cast hi)
  have hu : (⋃ n, D n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt (dist x (0 : E4))
    exact Set.mem_iUnion.mpr ⟨n,Metric.mem_closedBall.mpr hn.le⟩
  have hbig := tendsto_measure_iUnion_atTop (μ := ν) hm
  rw [hu] at hbig
  have hr := (ENNReal.tendsto_toReal hFin.ne).comp hbig
  let P := fun (l n : ℕ) => l ≤ n ∧ 0 < n ∧ ρ n ≤ ε l ∧ ρ n ≤ d ∧
    (Λ : Measure E4) (Metric.closedBall p (ρ n)) < ENNReal.ofReal (Aₚ + ε l / 2) ∧
    (ν Set.univ).toReal - ε l / 2 < (ν (D n)).toReal
  have hP (l : ℕ) : ∀ᶠ n in atTop, P l n := by
    have he := half_pos (hε l)
    have hl : (Λ : Measure E4) {p} < ENNReal.ofReal (Aₚ + ε l / 2) :=
      (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 (lt_add_of_pos_right _ he)
    obtain ⟨O,hp,hO,hL⟩ := ({p} : Set E4).exists_isOpen_lt_of_lt
      (μ := (Λ : Measure E4)) _ hl
    obtain ⟨a,ha,hsub⟩ := Metric.isOpen_iff.mp hO p (hp (Set.mem_singleton p))
    filter_upwards [eventually_ge_atTop l,eventually_gt_atTop (0 : ℕ),
      hρ.eventually_lt_const (hε l),hρ.eventually_lt_const hd,hρ.eventually_lt_const ha,
      hr.eventually (Ioi_mem_nhds (sub_lt_self _ he))] with n h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁,h₂,h₃.le,h₄.le,(measure_mono ((Metric.closedBall_subset_ball h₅).trans hsub)).trans_lt hL,h₆⟩
  obtain ⟨i,hi,hPi⟩ := a_strict_physical_cutoff_works_for_all_later_times P hP
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨ρ ∘ i,fun l => (i l : ℝ),fun _ _ h => hsρ (hi h),hρ.comp hi.tendsto_atTop,
    hcast.comp hi.tendsto_atTop,?_⟩
  intro l
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hPi l (i l) le_rfl
  refine ⟨?_,h₃,?_,?_,h₄,h₅,h₆⟩
  · change 0 < 1 / ((i l : ℝ)+1)
    positivity
  · change 0 < (i l : ℝ)
    exact_mod_cast h₂
  · change (l : ℝ) ≤ (i l : ℝ)
    exact_mod_cast h₁

theorem both_endpoints_are_uniform_on_the_same_physical_tail
    (j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ) (raw : ℕ → E4 → ℝ)
    (pad : ℕ → FiniteMeasure E4) (Kwin U : Set E4)
    (c : B2895NativeRetainedChildParameters) (p : E4) (seq : ℕ → ℕ) (Δ : ℝ)
    (Λ : FiniteMeasure E4) (ν : Measure E4) (d : ℝ)
    (hd : 0 < d) (hK : Metric.closedBall p d ⊆ Kwin)
    (hAtom : 0 < (Λ : Measure E4) {p}) (hFin : ν Set.univ < ⊤)
    (hΔ : Δ = ((Λ : Measure E4) {p}).toReal - (ν Set.univ).toReal)
    (hl : Tendsto (pad ∘ c.parentAt ∘ seq) atTop (𝓝 Λ))
    (hInner : ∀ v : ℝ,
      let D := Metric.closedBall (0 : E4) v
      let B := fun n => c.parentChart (seq n) '' D
      Tendsto (fun n => ((pad (c.parentAt (seq n)) : Measure E4) (B n)).toReal)
        atTop (𝓝 ((ν D).toReal)) ∧
      ∀ u : ℝ, 0 < u → ∀ᶠ n in atTop, B n ⊆ Metric.closedBall p u)
    (hU : IsOpen U) (hNN : ∀ n x, x ∈ U → 0 ≤ raw n x)
    (hRead : ∀ᶠ n in atTop,
      let m := c.parentAt (seq n)
      let φ := fun x : E4 => Y m + s m • x
      φ '' Kwin ⊆ U ∧ ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
        (pad m : Measure E4) B = ENNReal.ofReal (∫ x in φ '' B, raw (j m) x)) :
  let N := fun n => physicalRemainder pad c p (seq n)
  let φ := fun n x => Y (c.parentAt (seq n)) + s (c.parentAt (seq n)) • (x : E4)
  ∀ ε : ℕ → ℝ, (∀ l, 0 < ε l) → Tendsto ε atTop (𝓝 0) →
    ∃ r R : ℕ → ℝ, ∃ τ : ℕ → ℕ,
      StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ l, 0 < r l ∧ r l ≤ ε l ∧ 0 < R l ∧ (l : ℝ) ≤ R l) ∧
      Tendsto R atTop atTop ∧ StrictMono τ ∧
      ∀ l n, τ l ≤ n → ∀ u v : ℝ, r l/2 ≤ u → u ≤ r l → R l ≤ v → v ≤ 2 * R l →
        let D := physicalRemainderSet c p (seq n) u v
        c.parentChart (seq n) '' Metric.closedBall (0 : E4) v ⊆ Metric.closedBall p u ∧
        Metric.closedBall p u ⊆ Kwin ∧ MeasurableSet D ∧ φ n '' D ⊆ U ∧
        N n u v = (∫ x in φ n '' D, raw (j (c.parentAt (seq n))) x) ∧
        |N n u v - Δ| ≤ ε l := by
  intro N φ ε hε _hεlim
  let Aₚ := ((Λ : Measure E4) {p}).toReal
  let Q₀ := (ν Set.univ).toReal
  let a := fun n => (pad (c.parentAt (seq n)) : Measure E4)
  let B := fun n v => c.parentChart (seq n) '' Metric.closedBall (0 : E4) v
  obtain ⟨r,R,hr,hrlim,hRlim,hAll⟩ :=
    outer_and_inner_radii_exhaust_the_original_masses Λ p d ν hd hFin ε hε
  let P := fun (l n : ℕ) => ∀ u v : ℝ, r l/2 ≤ u → u ≤ r l → R l ≤ v → v ≤ 2 * R l →
    let D := physicalRemainderSet c p (seq n) u v
    B n v ⊆ Metric.closedBall p u ∧ Metric.closedBall p u ⊆ Kwin ∧
    MeasurableSet D ∧ φ n '' D ⊆ U ∧
    N n u v = (∫ x in φ n '' D, raw (j (c.parentAt (seq n))) x) ∧ |N n u v - Δ| ≤ ε l
  have hP (l : ℕ) : ∀ᶠ n in atTop, P l n := by
    obtain ⟨hr₀,_,hR₀,_,hrd,hhi,hLo⟩ := hAll l
    have he := half_pos (hε l)
    have ha : 0 < Aₚ := ENNReal.toReal_pos hAtom.ne' (measure_ne_top _ _)
    have hlow : ENNReal.ofReal (Aₚ - ε l / 2) < (Λ : Measure E4) (Metric.ball p (r l/2)) := by
      have h₁ := (ENNReal.ofReal_lt_ofReal_iff ha).2 (sub_lt_self Aₚ he)
      have heq : ENNReal.ofReal Aₚ = (Λ : Measure E4) {p} := ENNReal.ofReal_toReal (measure_ne_top _ _)
      rw [heq] at h₁
      exact h₁.trans_le (measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self (half_pos hr₀))))
    have htop : (ν (Metric.closedBall (0 : E4) (2 * R l))).toReal < Q₀ + ε l / 2 :=
      (ENNReal.toReal_mono hFin.ne (measure_mono (Set.subset_univ _))).trans_lt
        (lt_add_of_pos_right _ he)
    filter_upwards [d231_finite_open_eventual_lower hl Metric.isOpen_ball hlow,
      d231_closed_eventual_upper hl Metric.isClosed_closedBall hhi,
      (hInner (R l)).1.eventually (Ioi_mem_nhds hLo),
      (hInner (2 * R l)).1.eventually (Iio_mem_nhds htop),
      (hInner (2 * R l)).2 _ (half_pos hr₀),hRead] with n ho ho' hi hi' hsmall hread
    intro u v hu hu' hv hv' D
    have hsmall' : B n v ⊆ Metric.closedBall p u :=
      ((Set.image_mono (Metric.closedBall_subset_closedBall hv')).trans hsmall).trans
        (Metric.closedBall_subset_closedBall hu)
    have hinside : Metric.closedBall p u ⊆ Kwin :=
      (Metric.closedBall_subset_closedBall (hu'.trans hrd)).trans hK
    have hc : Continuous (c.parentChart (seq n)) :=
      by
        have hz : Continuous (fun _ : E4 => c.inheritedCenters (seq n)) := continuous_const
        have ha : Continuous (fun _ : E4 => 8 * c.inheritedScales (seq n)) := continuous_const
        have ht := hz.add (ha.smul continuous_id)
        exact ht
    have hm : MeasurableSet (B n v) :=
      ((isCompact_closedBall _ _).image hc).isClosed.measurableSet
    have hD : MeasurableSet D := Metric.isClosed_closedBall.measurableSet.diff hm
    have hsub : D ⊆ Kwin := fun _ h => hinside h.1
    have hφ : φ n '' D ⊆ U := (Set.image_mono hsub).trans hread.1
    refine ⟨hsmall',hinside,hD,hφ,?_,?_⟩
    · change ((pad (c.parentAt (seq n)) : Measure E4) D).toReal = _
      rw [hread.2 D hD hsub]
      apply ENNReal.toReal_ofReal
      apply integral_nonneg_of_ae
      apply ae_restrict_of_ae_restrict_of_subset hφ
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      exact hNN _ _ hx
    · let O := Metric.closedBall p u
      have hEq : N n u v + (a n (B n v)).toReal = (a n O).toReal := by
        have hh := measure_sdiff_add_inter (μ := a n) O hm
        rw [Set.inter_eq_self_of_subset_right hsmall'] at hh
        change (a n (O \ B n v)).toReal + (a n (B n v)).toReal = (a n O).toReal
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),hh]
      have hO : Aₚ - ε l/2 ≤ (a n O).toReal := by
        have ho₀ : ENNReal.ofReal (Aₚ - ε l/2) ≤ a n O := ho.le.trans (measure_mono
          (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hu)))
        by_cases hz : 0 ≤ Aₚ - ε l/2
        · simpa only [ENNReal.toReal_ofReal hz] using ENNReal.toReal_mono (measure_ne_top _ _) ho₀
        · exact (le_of_not_ge hz).trans ENNReal.toReal_nonneg
      have hO' : (a n O).toReal < Aₚ + ε l/2 :=
        (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1
          ((measure_mono (Metric.closedBall_subset_closedBall hu')).trans_lt ho')
      have hI : Q₀ - ε l/2 < (a n (B n v)).toReal := lt_of_lt_of_le
        (show Q₀ - ε l/2 < (a n (B n (R l))).toReal from hi)
        (ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono (Set.image_mono (Metric.closedBall_subset_closedBall hv))))
      have hI' : (a n (B n v)).toReal < Q₀ + ε l/2 := lt_of_le_of_lt
        (ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono (Set.image_mono (Metric.closedBall_subset_closedBall hv'))))
        (show (a n (B n (2*R l))).toReal < Q₀ + ε l/2 from hi')
      change Δ = Aₚ - Q₀ at hΔ
      exact abs_le.mpr ⟨by linarith only [hO,hI',hEq,hΔ],by linarith only [hO',hI,hEq,hΔ]⟩
  obtain ⟨τ,hτ,hlate⟩ := a_strict_physical_cutoff_works_for_all_later_times P hP
  refine ⟨r,R,τ,hr,hrlim,?_,hRlim,hτ,hlate⟩
  intro l
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hAll l
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem the_uniform_reads_give_the_two_end_bound_and_criterion
    (j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ) (raw : ℕ → E4 → ℝ)
    (pad : ℕ → FiniteMeasure E4) (Kwin U : Set E4)
    (c : B2895NativeRetainedChildParameters) (p : E4) (seq : ℕ → ℕ) (Δ : ℝ)
    (hΔ : 0 ≤ Δ)
    (h :
      let N := fun n => physicalRemainder pad c p (seq n)
      let φ := fun n x => Y (c.parentAt (seq n)) + s (c.parentAt (seq n)) • (x : E4)
      ∀ ε : ℕ → ℝ, (∀ l, 0 < ε l) → Tendsto ε atTop (𝓝 0) →
        ∃ r R : ℕ → ℝ, ∃ τ : ℕ → ℕ,
          StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧
          (∀ l, 0 < r l ∧ r l ≤ ε l ∧ 0 < R l ∧ (l : ℝ) ≤ R l) ∧
          Tendsto R atTop atTop ∧ StrictMono τ ∧
          ∀ l n, τ l ≤ n → ∀ u v : ℝ, r l/2 ≤ u → u ≤ r l → R l ≤ v → v ≤ 2 * R l →
            let D := physicalRemainderSet c p (seq n) u v
            c.parentChart (seq n) '' Metric.closedBall (0 : E4) v ⊆ Metric.closedBall p u ∧
            Metric.closedBall p u ⊆ Kwin ∧ MeasurableSet D ∧ φ n '' D ⊆ U ∧
            N n u v = (∫ x in φ n '' D, raw (j (c.parentAt (seq n))) x) ∧
            |N n u v - Δ| ≤ ε l) :
    physicalAnnularLaw j Y s raw pad Kwin U c p seq Δ := by
  let N := fun n => physicalRemainder pad c p (seq n)
  let ε := fun l : ℕ => 1 / ((l : ℝ)+1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨r,R,τ,_,hr,hgood,hR,_,hall⟩ := h ε (fun _ => by dsimp [ε]; positivity) hε
  have hbound (η : ℝ) (he : 0 < η) :
      ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
        ∀ᶠ n in atTop, ∀ u v : ℝ, 0 < u → u ≤ a → B ≤ v → N n u v ≤ Δ + η := by
    obtain ⟨l,hl⟩ := (hε.eventually_lt_const he).exists
    obtain ⟨hr₀,_,hR₀,_⟩ := hgood l
    refine ⟨r l,R l,hr₀,hR₀,?_⟩
    filter_upwards [eventually_ge_atTop (τ l)] with n hn
    intro u v _ hu hv
    have he' : |N n (r l) (R l) - Δ| ≤ ε l :=
      (hall l n hn _ _ (half_le_self hr₀.le) le_rfl le_rfl (by linarith : R l ≤ 2*R l)).2.2.2.2.2
    have hsub : physicalRemainderSet c p (seq n) u v ⊆
        physicalRemainderSet c p (seq n) (r l) (R l) := by
      intro x hx
      refine ⟨Metric.closedBall_subset_closedBall hu hx.1,fun hx' => hx.2 ?_⟩
      exact Set.image_mono (Metric.closedBall_subset_closedBall hv) hx'
    have hle : N n u v ≤ N n (r l) (R l) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    linarith only [hle,(abs_le.mp he').2,hl]
  refine ⟨h,hbound,?_,?_⟩
  · intro u v hu hU hV η he
    obtain ⟨a,B,ha,_,h₁⟩ := hbound η he
    filter_upwards [h₁,hU.eventually_lt_const ha,hV.eventually (eventually_ge_atTop B)] with n hn h₂ h₃
    exact hn (u n) (v n) (hu n) h₂.le h₃
  · constructor
    · intro hz
      by_contra hne
      have hp : 0 < Δ := lt_of_le_of_ne hΔ (Ne.symm hne)
      obtain ⟨a,B,ha,_,h₁⟩ := hz (Δ/2) (half_pos hp)
      obtain ⟨l,hl,ha',hB⟩ := ((hε.eventually_lt_const (half_pos hp)).and
        ((hr.eventually_lt_const ha).and (hR.eventually (eventually_ge_atTop B)))).exists
      obtain ⟨n,hn,ht⟩ := (h₁.and (eventually_ge_atTop (τ l))).exists
      obtain ⟨hr₀,_,hR₀,_⟩ := hgood l
      have he' : |N n (r l) (R l) - Δ| ≤ ε l :=
        (hall l n ht _ _ (half_le_self hr₀.le) le_rfl le_rfl (by linarith : R l ≤ 2*R l)).2.2.2.2.2
      have hne' : N n (r l) (R l) ≤ Δ/2 := hn _ _ hr₀ ha'.le hB
      linarith only [hne',(abs_le.mp he').1,hl]
    · intro hz η he
      simpa only [hz,zero_add,N] using hbound η he

theorem the_annular_test_refines_on_its_own_original_extraction
    {m : ℕ} {b : OrthonormalBasis (Fin m) ℝ V} {X : Submodule ℝ (Jet 2)}
    {δ E Q C₃ C₆ Csec M E₀ : ℝ} {U : Set E4} {g : MetricField}
    {A : ℕ → Fin 4 → E4 → V} {J : ℕ → Fin 4 → Fin 4 → E4 → V}
    {e : ℕ → E4 → ℝ} {source j : ℕ → ℕ} {Y : ℕ → E4} {s : ℕ → ℝ}
    {pad : ℕ → FiniteMeasure E4} {Lpad : FiniteMeasure E4} {p : E4} {margin : ℝ}
    {c : B2895NativeRetainedChildParameters} {t : ℕ → ℕ} {ν : Measure E4} {k : ℤ}
    {tail more : (ℕ → ℕ) → Prop}
    (hq₀ : physicalRetainedWithTail b X δ E Q C₃ C₆ Csec M E₀ U g A J e source j Y s pad Lpad p margin c t ν k tail)
    (himp : ∀ seq, tail seq → more seq) :
    physicalRetainedWithTail b X δ E Q C₃ C₆ Csec M E₀ U g A J e source j Y s pad Lpad p margin c t ν k more := by
  obtain ⟨d₀,C,hC,hCover,i,j₁,x,η,r,q,startC,G,hi,hji,hz,hη,hBall,hr,hq,hiStart,
    hLower,hPos,hRelative,hScalar,a,L,H,DH,ha,hLG,hN,hL,hFweak,hDH,hDesc,hMassCap,hFinite,
    hAnchor,hAnchorPos,hRestrict,hTest,idx,Gu,Av,Fg,hAt,hAt0,hGu,hGlued,hAv,hAm,hF,hASD,
    hGlue,hEcont,hEint,hMeasure,hIntegral,hPositive,hBound,hNonflat,hInv,hSave,hTwo,
    hseq,hps,hl,hRead,hTests⟩ := hq₀
  exact ⟨d₀,C,hC,hCover,i,j₁,x,η,r,q,startC,G,hi,hji,hz,hη,hBall,hr,hq,hiStart,
    hLower,hPos,hRelative,hScalar,a,L,H,DH,ha,hLG,hN,hL,hFweak,hDH,hDesc,hMassCap,hFinite,
    hAnchor,hAnchorPos,hRestrict,hTest,idx,Gu,Av,Fg,hAt,hAt0,hGu,hGlued,hAv,hAm,hF,hASD,
    hGlue,hEcont,hEint,hMeasure,hIntegral,hPositive,hBound,hNonflat,hInv,hSave,hTwo,
    hseq,hps,hl,himp _ hRead,hTests⟩

theorem the_retained_measure_reads_its_annulus_on_the_exact_same_sequence
    {m : ℕ} {b : OrthonormalBasis (Fin m) ℝ V} {X : Submodule ℝ (Jet 2)}
    {δ E Q C₃ C₆ Csec M E₀ : ℝ} {U : Set E4} {g : MetricField}
    {A : ℕ → Fin 4 → E4 → V} {J : ℕ → Fin 4 → Fin 4 → E4 → V}
    {e : ℕ → E4 → ℝ} {source j : ℕ → ℕ} {Y : ℕ → E4} {s : ℕ → ℝ}
    {pad : ℕ → FiniteMeasure E4} {Lpad : FiniteMeasure E4} {p : E4} {margin : ℝ}
    {c : B2895NativeRetainedChildParameters} {t : ℕ → ℕ} {ν : Measure E4} {k : ℤ}
    (x₀ : E4) (Kwin : Set E4) (δp : ℝ) (raw : ℕ → E4 → ℝ)
    (physical : ℕ → Measure E4) (w : B2895NativeRetainedChildRead x₀ p Kwin U δp j Y s raw pad Lpad)
    (hw : w.parameter = c)
    (hsPos : ∀ n, 0 < s n) (hU : IsOpen U)
    (hd : 0 < margin) (hDisk : Metric.closedBall p margin ⊆ interior Kwin)
    (hAtom : 0 < (Lpad : Measure E4) {p})
    (hPhys : ∀ n, physical n = (volume : Measure E4).withDensity
        (fun x => ENNReal.ofReal (e (source (j n)) x)))
    (hPad : ∀ n, (pad n : Measure E4) =
        (Measure.map (actualLargeWeakLogInverseDilation (Y n) (s n)) (physical n)).restrict Kwin)
    (hNN : ∀ n x, x ∈ U → 0 ≤ raw n x)
    (hRead : ∀ᶠ n in atTop, (fun x : E4 => Y n + s n • x) '' Kwin ⊆ U ∧
        ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
          (pad n : Measure E4) B = ENNReal.ofReal
            (∫ x in (fun x : E4 => Y n + s n • x) '' B, raw (j n) x))
    (hq₀ : RetainedQuantumOf b X δ E Q C₃ C₆ Csec M E₀ U g A J e source j Y s pad Lpad p margin c t ν k)
    (hCharge : 4 * Real.pi ^ 2 * (-(k : ℝ)) = (ν Set.univ).toReal)
    (hAll : ν Set.univ ≤ (Lpad : Measure E4) {p}) :
    let Δ := ((Lpad : Measure E4) {p}).toReal - 4 * Real.pi ^ 2 * (-(k : ℝ))
    0 ≤ Δ ∧ physicalRetainedWithTail b X δ E Q C₃ C₆ Csec M E₀ U g A J e source j Y s pad Lpad p margin c t ν k
      (fun seq => physicalAnnularLaw j Y s raw pad Kwin U c p seq Δ) := by
  classical
  subst c
  let c := w.parameter
  intro Δ
  have hdif : Δ = ((Lpad : Measure E4) {p}).toReal - (ν Set.univ).toReal :=
    congrArg (fun a => ((Lpad : Measure E4) {p}).toReal - a) hCharge
  have hΔ : 0 ≤ Δ := by
    rw [hdif]
    exact sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top _ _) hAll)
  obtain ⟨d₀,C,hC,hCover,i,j₁,x,η,r,q,startC,G,hi,hji,hz,hη,hBall,hr,hq,hiStart,
    hLower,hPos,hRelative,hScalar,a,L,H,DH,ha,hLG,hN,hL,hFweak,hDH,hDesc,hMassCap,hFinite,
    hAnchor,hAnchorPos,hRestrict,hTest,idx,Gu,Av,Fg,hAt,hAt0,hGu,hGlued,hAv,hAm,hF,hASD,
    hGlue,hEcont,hEint,hMeasure,hIntegral,hPositive,hBound,hNonflat,hInv,hSave,hTwo,
    hseq,hps,hl,hTests⟩ := hq₀
  refine ⟨hΔ,d₀,C,hC,hCover,i,j₁,x,η,r,q,startC,G,hi,hji,hz,hη,hBall,hr,hq,hiStart,
    hLower,hPos,hRelative,hScalar,a,L,H,DH,ha,hLG,hN,hL,hFweak,hDH,hDesc,hMassCap,hFinite,
    hAnchor,hAnchorPos,hRestrict,hTest,idx,Gu,Av,Fg,hAt,hAt0,hGu,hGlued,hAv,hAm,hF,hASD,
    hGlue,hEcont,hEint,hMeasure,hIntegral,hPositive,hBound,hNonflat,hInv,hSave,hTwo,
    hseq,hps,hl,?_,hTests⟩
  let seq := fun n => t (r (q (a n))) + C.sup d₀.N
  let pre := fun n => B2916OriginalRescaledPhysicalMeasure e (source ∘ c.physicalRow j)
    (c.center Y s) (c.scale s) (seq n)
  let measures := fun n => (pad (c.parentAt (seq n)) : Measure E4)
  have hEq (n : ℕ) (D : Set E4) (hm : MeasurableSet D)
      (hiD : MeasurableSet (c.parentChart (seq n) '' D))
      (hsub : c.parentChart (seq n) '' D ⊆ Metric.closedBall p margin) :
      pre n D = measures n (c.parentChart (seq n) '' D) :=
    the_original_chart_test_preserves_the_exact_mass c e source j Y s physical pad Kwin
      (seq n) D hm (hsPos _) (w.exact_scale_chart _).2.1 (w.exact_scale_chart _).2.2.2
      (hPhys _) (hPad _) (w.exact_scale_chart _).1 hiD (hsub.trans (hDisk.trans interior_subset))
  have hBallRead := the_closed_rescaled_ball_is_a_finite_original_test d₀.z pre ν
    measures c seq p margin d₀.cover hTest hseq w.parent_center_limit w.parent_scale_limit
    hEq hd hFinite
  have ht : StrictMono (c.parentAt ∘ seq) := (w.observed_strict.comp w.child_strict).comp hseq
  refine the_uniform_reads_give_the_two_end_bound_and_criterion j Y s raw pad Kwin U c p seq Δ hΔ ?_
  exact both_endpoints_are_uniform_on_the_same_physical_tail j Y s raw pad Kwin U c p seq Δ
    Lpad ν margin hd (hDisk.trans interior_subset) hAtom hFinite hdif hl hBallRead
    hU hNN (ht.tendsto_atTop.eventually hRead)

def ExactPositiveAtomAnnularDefect : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀
    (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (εg δg E Q C₃ C₆ Csec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < εg ∧ 0 < δg ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < Csec ∧
      ∀ (x₀ p : E4) (K₀ O U Kwin : Set E4) (θ : E4 → ℝ) (g : MetricField)
        (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
        (M E₀ d : ℝ) (source j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
        (physical : ℕ → Measure E4) (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4),
      let raw := fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n))
      let e := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ → x₀ ∈ U →
      Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
      g x₀ = 1 → Measurable g →
      (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
      (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
      (∀ x ∈ K₀, (g x).PosDef) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
      0 ≤ M → ActualB2150NativeProjectedEnvelope g U A J M →
      IsCompact Kwin → 0 < d → Metric.closedBall p d ⊆ interior Kwin →
      0 ≤ E₀ → (∀ n, (∫ x, e (source n) x) ≤ E₀) →
      StrictMono j → Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) → (∀ n, 0 < s n) →
      0 < (Lpad : Measure E4) {p} → Tendsto pad atTop (𝓝 Lpad) →
      (∀ n, physical n = (volume : Measure E4).withDensity
        (fun x => ENNReal.ofReal (e (source (j n)) x))) →
      (∀ n, (pad n : Measure E4) =
        (Measure.map (actualLargeWeakLogInverseDilation (Y n) (s n)) (physical n)).restrict Kwin) →
      (∀ᶠ n in atTop, (fun x : E4 => Y n + s n • x) '' Kwin ⊆ U ∧
        ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
          (pad n : Measure E4) B = ENNReal.ofReal
            (∫ x in (fun x : E4 => Y n + s n • x) '' B, raw (j n) x)) →
      (Lpad : Measure E4) Set.univ ≤ ENNReal.ofReal E₀ ∧
      let δp := PositiveAtomCut Lpad p εg
      δp = min ((Lpad : Measure E4) {p}).toReal (εg^2/2) ∧ 0 < δp ∧
      ENNReal.ofReal δp ≤ (Lpad : Measure E4) {p} ∧
      ∃ w : B2895NativeRetainedChildRead x₀ p Kwin U δp j Y s raw pad Lpad,
        let c := w.parameter
        let row := source ∘ c.physicalRow j
        let y := c.center Y s
        let ρ := c.scale s
        0 < c.retainedMass ∧ c.retainedMass < δp ∧
        (∀ n, ENNReal.ofReal (δp/2) ≤ (pad (c.observed n) : Measure E4)
          (Metric.closedBall p (c.observedRadius n))) ∧
        (∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8),
          (ρ n)^4 * e (row n) (c.chart Y s n x)) = c.retainedMass) ∧
        B2903SameChildCompactWindows b X tr εg δg E Q C₃ C₆ Csec M c.retainedMass
          x₀ U g A J e row y ρ ∧
        B2903ActualCountableChildStages b X εg δg E Q C₃ C₆ Csec M x₀ U g A J e row y ρ ∧
        ∀ t : ℕ → ℕ, StrictMono t →
        ∃ (ν : Measure E4) (k : ℤ),
          RetainedQuantumOf b X δg E Q C₃ C₆ Csec M E₀ U g A J e source j Y s
            pad Lpad p d c t ν k ∧
          k < 0 ∧ 4 * Real.pi ^ 2 * (-(k : ℝ)) = (ν Set.univ).toReal ∧
          4 * Real.pi ^ 2 ≤ (ν Set.univ).toReal ∧
          ν Set.univ ≤ (Lpad : Measure E4) {p} ∧
          ((Lpad : Measure E4) {p}).toReal ≤ E₀ ∧
          let Aₚ := ((Lpad : Measure E4) {p}).toReal
          let Δ := Aₚ - 4 * Real.pi ^ 2 * (-(k : ℝ))
          0 ≤ Δ ∧
          physicalRetainedWithTail b X δg E Q C₃ C₆ Csec M E₀ U g A J e source j Y s
            pad Lpad p d c t ν k (fun seq =>
              physicalAnnularLaw j Y s raw pad Kwin U c p seq Δ)

theorem the_original_positive_atom_controls_its_actual_annular_defect :
    ExactPositiveAtomAnnularDefect := by
  classical
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro m b
  obtain ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCsec,hAtlas⟩ :=
    every_actual_positive_interior_atom_pays_for_its_retained_quantized_descendant m b
  refine ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCsec,?_⟩
  intro x₀ p K₀ O U Kwin θ g A J M E₀ d source j Y s physical pad Lpad raw e
    hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth hgPos
    hWeak hLp hM hForce hKwin hd hDisk hE₀ hCap hj hY hs hsPos hAtom hPadWeak hPhys hPad hRead
  obtain ⟨hTot,hCut,hδpos,hLower,w,hα,hαδ,hObs,hInner,hWindows,hCount,hChoose⟩ :=
    hAtlas x₀ p K₀ O U Kwin θ g A J M E₀ d source j Y s physical pad Lpad
      hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth hgPos
      hWeak hLp hM hForce hKwin hd hDisk hE₀ hCap hj hY hs hsPos hAtom hPadWeak hPhys hPad hRead
  obtain ⟨_,hEq,hNN,_⟩ := actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature
    K₀ O U θ g A J source hK₀ hU (hUO.trans hOK) hθ hθBounds hθOne hgCont hgPos hWeak hLp
  have hRaw : ∀ n x, x ∈ U → 0 ≤ raw n x := by
    intro n x hx
    exact le_trans (hNN n x) (hEq n hx).le
  refine ⟨hTot,hCut,hδpos,hLower,w,hα,hαδ,hObs,hInner,hWindows,hCount,?_⟩
  intro t ht
  obtain ⟨ν,k,hq,hneg,hpay,hfloor,hdom,hcap⟩ := hChoose t ht
  refine ⟨ν,k,hq,hneg,hpay,hfloor,hdom,hcap,?_⟩
  exact the_retained_measure_reads_its_annulus_on_the_exact_same_sequence
    x₀ Kwin (PositiveAtomCut Lpad p εg) raw physical w rfl hsPos hU hd hDisk hAtom
    hPhys hPad hRaw hRead hq hpay hdom

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_closed_rescaled_ball_is_a_finite_original_test
  let some (.thmInfo info) := env.find? decl | throwError "B2976 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure.the_actual_closed_native_test_chart_has_its_protected_base_ball, 1),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedQuantumIsChargedToItsOwnParentAtom.finite_chart_images_shrink_to_parent, 8),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedQuantumIsChargedToItsOwnParentAtom.every_borel_subset_of_a_finite_test, 9)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2976 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2976_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2976 unexpected axioms {decl} {axs}"
  logInfo m!"B2976_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``outer_and_inner_radii_exhaust_the_original_masses
  let some (.thmInfo info) := env.find? decl | throwError "B2976 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalPhysicalEnergyHasItsJointFirstHitPrefixDiagonal.a_strict_physical_cutoff_works_for_all_later_times, 2)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2976 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2976_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2976 unexpected axioms {decl} {axs}"
  logInfo m!"B2976_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``both_endpoints_are_uniform_on_the_same_physical_tail
  let some (.thmInfo info) := env.find? decl | throwError "B2976 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``outer_and_inner_radii_exhaust_the_original_masses, 8),
    (``d231_finite_open_eventual_lower, 7),
    (``d231_closed_eventual_upper, 7),
    (``KnotHolonomy.ProofExecution20261113.OriginalPhysicalEnergyHasItsJointFirstHitPrefixDiagonal.a_strict_physical_cutoff_works_for_all_later_times, 2)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2976 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2976_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2976 unexpected axioms {decl} {axs}"
  logInfo m!"B2976_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_retained_measure_reads_its_annulus_on_the_exact_same_sequence
  let some (.thmInfo info) := env.find? decl | throwError "B2976 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``the_original_chart_test_preserves_the_exact_mass, 20),
    (``the_closed_rescaled_ball_is_a_finite_original_test, 15),
    (``the_uniform_reads_give_the_two_end_bound_and_criterion, 13),
    (``both_endpoints_are_uniform_on_the_same_physical_tail, 22)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2976 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2976_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2976 unexpected axioms {decl} {axs}"
  logInfo m!"B2976_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_original_positive_atom_controls_its_actual_annular_defect
  let some (.thmInfo info) := env.find? decl | throwError "B2976 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalEveryPositiveInteriorAtomHasItsActualQuantizedDescendant.every_actual_positive_interior_atom_pays_for_its_retained_quantized_descendant, 2),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD.actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature, 18),
    (``the_retained_measure_reads_its_annulus_on_the_exact_same_sequence, 40)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2976 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2976_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2976 unexpected axioms {decl} {axs}"
  logInfo m!"B2976_STD3 {decl} {axs}"

#print axioms the_original_positive_atom_controls_its_actual_annular_defect
end KnotHolonomy.ProofExecution20261113.OriginalRetainedChargeDeterminesItsPhysicalAnnularDefect
