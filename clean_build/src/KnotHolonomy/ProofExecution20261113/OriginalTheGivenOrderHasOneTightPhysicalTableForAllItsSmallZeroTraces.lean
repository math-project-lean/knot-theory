import KnotHolonomy.ProofExecution20261113.OriginalClassifiedChargedEscapeHasSmallCommonTimesInEveryFarBand

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 197000
set_option synthInstance.maxHeartbeats 8200000
set_option synthInstance.maxSize 8800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1660000000
open Set Filter Function MeasureTheory Manifold Bundle TopologicalSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceIsSaturatedInItsOrdinaryGaugeCharts
open OriginalOrdinaryCoulombSlicesSupplyTheirFullGaugeRealCharts
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open KnotHolonomy.ProofExecution20261113.OriginalNestedPhysicalRegionsNeedOnlyOneSmallDropPeriod
open KnotHolonomy.ProofExecution20261113.OriginalEscapeNeedsNoExtraSectorOrChargeInput
open KnotHolonomy.ProofExecution20261113.OriginalCompatibleBirthCoversCanStayBelowOnePhysicalBubble
open Set KnotHolonomy
open KnotHolonomy.Dots.Interface
open KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers
open KnotHolonomy KnotHolonomy.Handoff20261011 KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Analysis.TwistedCircleGap
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113.OriginalCompletedCurvaturesExcludeConcentrationOnEveryCompactBody
open KnotHolonomy.ProofExecution20261113.OriginalSharpTraceHasItsUniformActualSelfDualBound
open KnotHolonomy.ProofExecution20261113.OriginalDominatingDivisorsControlBothActualUncutEnds
open KnotHolonomy.ProofExecution20261113.OriginalWorkingDiskEscapeHasOneCommonConeAndPhysicalCutThreshold
open OriginalWorkingDiskEscapeAvoidsConcentrationOnEveryActualCompactBody
open OriginalActualEscapeAtOneAdmissibleOrderAvoidsAllIntegerCoverShifts
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open OriginalWorkingDiskEscapeHasATrueSeparatedPairOrUniformlyTightEnds
open OriginalFinitePhysicalFlatDifferencePreservesEveryMeridionalCondition
open OriginalActualEndCorrectionIsTheTrueFlatCubicOnEachPhysicalSlice
open OriginalSmallSliceComparisonDeterminesItsTrueFlatConnectionAndFullHolonomy
local instance (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
open scoped ENat
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Geometry.IntrinsicImmersedDisk
open KnotHolonomy.Geometry.SurfaceGenus
open KnotHolonomy.Family
open KnotHolonomy.ContractRevision20261024.SourceClassicalInvariants
open KnotHolonomy.ProofContracts20261013.GeometryOriginalInvariants
open OriginalWorkingDiskEscapeIsTightOrHasSeparatedTrueMeridionalFlatCubics
open OriginalFullConclusionIsExactlyOneMinimizingSourceDiskBound
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.Dots.Development.ReferenceConnection
open OriginalConclusionsOrASeparatedEscapeOnTheLiteralMinimizingSourceDisk
open OriginalGenericBoundaryReferenceExistsOnEveryKnot
open OriginalSourceFlatClassificationUsesTheTwoLiteralNormalForms
open OriginalFiniteFlatDifferencesAreMeridionalAndTheIncomingLimitIsPureGauge
open OriginalTwoEndNoncompactFlatChargeIsNeverSeparatedFromTheActualLattice
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open OriginalSixConclusionsOrANoncompactEscapeWithUniformlyTightActualCurvature OriginalEveryEscapingTupleWithTheFullEnergyMarginKeepsTheActualPhysicalAlignment
open OriginalSmallMetricAlignmentAndCoulombRatiosUseTheSamePhysicalSubsequence OriginalSixConclusionsOrAnEscapeWithAllPhysicalLimitsOnEveryCompactCore
open OriginalDominatedBoundaryGradientsHaveAnActualPhysicalPointwiseBound
open OriginalBoundaryHolonomyGradientKeepsItsActualDominatingDivisors
open OriginalSixConclusionsOrTheSameActualEscapeWithSmallCoresAndClassicalCoulombRatios OriginalOneCommonRefinementOfTheActualPhysicalGaugesHasStrongFirstDerivativesOnEveryInnerWindow
open OriginalTheSixConclusionsOrTheActualEscapeWithStrongCoulombDerivativesAcrossTheCommonCover OriginalBothActualPriorChoicesGiveStrongThirdOrderJetsOnTheSamePhysicalCoverOfEveryZeroTrace
open scoped Classical
open OriginalTheSameStrongPhysicalCoverHasActualContinuousGaugesOnEachCompactCore
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
open OriginalASDMeasuredAdmissionFromCompactWeakJets (EndFrameMeasurable)
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
open OriginalPerturbationUncutGradientMeasure
open KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreHasItsActualUncutSpatialDifference
open KnotHolonomy.ProofExecution20261113.OriginalSmallSpatialRowsControlTheirActualFlatRelativeChernIntegral
open OriginalSmoothCoreHasVanishingTwoEndBandIntegrals

open OriginalPhysicalEscapeForcesTwoActualFlatComparisonsSeparatedAfterSubtraction

namespace KnotHolonomy.ProofExecution20261113.OriginalTheGivenOrderHasOneTightPhysicalTableForAllItsSmallZeroTraces

universe u

private theorem trace_square {x r : ℝ} (hx : 0 ≤ x) (hr : x ≤ r) (h₁ : r < 1) :
    x^2 ≤ r := by
  calc x^2 = x * x := pow_two x
       _ ≤ x * 1 := mul_le_mul_of_nonneg_left (hr.trans h₁.le) hx
       _ ≤ r := by simpa using hr

private theorem trace_gap {V R Y t γ Δ : ℝ} (hR : 0 < R) (hR₁ : R < 1)
    (hsmall : R ≤ Δ / (2 * (4 * Real.pi^2 + 1)))
    (hg : 0 ≤ γ) (hgR : |γ| ≤ R) (ht : 0 ≤ t) (htR : t ≤ R)
    (hY : 0 ≤ Y) (hcap : Y ≤ 4 * Real.pi^2)
    (hE : (1 - γ^2) * Y ≤ V + 2 * (1/2 : ℝ)^2 * t^2) :
    Y ≤ V + Δ / 2 := by
  have hgSq := trace_square hg ((le_abs_self _).trans hgR) hR₁
  have htSq := trace_square ht htR hR₁
  have hcost := mul_le_mul hgSq hcap hY hR.le
  have hRΔ : R * (2 * (4 * Real.pi^2 + 1)) ≤ Δ :=
    (le_div_iff₀ (by positivity)).mp hsmall
  linarith only [hE, hcost, htSq, hRΔ, hR]

private theorem no_signed_lattice_point_in_the_same_margin
    {ν : ℕ} {phase V Δ charge : ℝ}
    (hcontrol : ∀ (Q : ℝ) (s k : ℤ), 0 ≤ Q → Q ≤ V + Δ →
      |s| ≤ 1 → Q = 2 * Real.pi ^ 2 *
        ((s : ℝ) * phase + 2 * (k : ℝ) / (ν : ℝ)) → |Q| ≤ 0)
    (hcost : |charge| ≤ V + Δ)
    (hlattice : ∃ s k : ℤ, |s| ≤ 1 ∧ charge = 2 * Real.pi ^ 2 *
      ((s : ℝ) * phase + 2 * (k : ℝ) / (ν : ℝ))) :
    charge = 0 := by
  obtain ⟨s, k, hs, hk⟩ := hlattice
  have hzero : |charge| ≤ 0 := by
    rcases le_total 0 charge with h | h
    · exact hcontrol charge s k h ((le_abs_self _).trans hcost) hs hk
    · have h' : -charge = 2 * Real.pi ^ 2 *
          (((-s : ℤ) : ℝ) * phase + 2 * ((-k : ℤ) : ℝ) / (ν : ℝ)) := by
        rw [hk, Int.cast_neg, Int.cast_neg]
        ring
      simpa only [abs_neg] using
        hcontrol (-charge) (-s) (-k) (neg_nonneg.mpr h)
          ((neg_le_abs _).trans hcost) (by simpa only [abs_neg] using hs) h'
  exact le_antisymm ((le_abs_self charge).trans hzero) (neg_nonpos.mp ((neg_le_abs charge).trans hzero))

/-- Any one of the two orders already equipped with its true two-cut estimate works.
The new tolerance is selected before the geometry, the body table and the sequence. -/
theorem the_given_order_has_one_tight_physical_table_for_all_its_small_zero_traces :
  ∀ (m : ℕ) (hm : 2 ≤ m) (r : ParameterInterval m) (ha : r ∈ spectralParameters m),
    let x : SourceSpectralPoint := ⟨m, hm, r, ha⟩
    let freq : ℝ := r
    freq = 2 / (21 * (m : ℝ)) →
    ∀ d₀ : ℕ, (d₀ = 4 ∨ d₀ = 5) →
    let ν := 21 * m * d₀
    (let L := 2 * Real.pi ^ 2 * min x.phaseAction (freq / 30)
      let Λ := fun (σ z : ℤ) =>
        2 * Real.pi ^ 2 * ((σ : ℝ) * x.phaseAction + 2 * (z : ℝ) / (ν : ℝ))
      let V := 4 * Real.pi ^ 2 * 4 * ((m : ℝ) / 87) * freq ^ 2
      ∃ Δ : ℝ, 0 < Δ ∧ V + 4 * Δ ≤ L ∧
      ∀ (T Q P : ℝ) (J : Bool → ℝ) (σ z : ℤ),
        0 ≤ P → P ≤ Δ → 0 ≤ T → T ≤ V + Δ → Q ≤ T → T ≤ Q + P →
        |J true| + |J false| ≤ Δ → |σ| ≤ 1 → Q - J true + J false = Λ σ z →
        σ = 0 ∧ z = 0 ∧ |Q| ≤ |J true| + |J false| ∧
        T ≤ |J true| + |J false| + P ∧
        (∀ (κ j : ℝ) (s k : ℤ), |s| ≤ 1 → |κ| ≤ T + P →
          |j| ≤ Δ → κ - j = Λ s k → s = 0 ∧ k = 0)) →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} (S : ASDSetup.Raw.{u} disk ν freq),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    ActualSourceFrameReads S →
    ∀ p : ℕ, (p : ℝ) ≤ (m : ℝ) / 87 →
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference = 4 * (p : ℝ) * freq^2 →
      (∀ (C : ∀ e : Bool, SmoothConnection (ASDGeometry.endKnot (K := K) e)) (Γ : Bool → ℝ),
        (∀ e : Bool,
          let k := ASDGeometry.endKnot (K := K) e
          let μ := endBaseVolume K ν e
          let β := fun y => formRows ν (C e) y - formRows ν (S.boundary e) y
          let Q := quadraticRows ν (C e) (S.boundary e)
          MemLp β 2 μ ∧ MemLp Q 2 μ ∧
          Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q y) ∂μ) ∧
          ∃ A : FlatConnection k, A.val = C e) →
          ∃ σ z : ℤ, |σ| ≤ 1 ∧ Γ true - Γ false = 2 * Real.pi ^ 2 *
              ((σ : ℝ) * x.phaseAction +
                2 * (z : ℝ) / (ν : ℝ))) →
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0),
    (∀ i q, q ∈ tsupport (Z i).ζ → ¬ ActiveEnd S q) →
    ∃ (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further D Ω ∧
      ∀ («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
        (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ)
        (b : Coefficients),
        0 ≤ γ → |γ| ≤ ρ → ‖b‖ ≤ ρ → |γ| ≤ 1/8 → (ν : ℝ) * ‖b‖^2 ≤ 1 →
        smallSelection γ path ε C M L B →
        ∀ (y : ℕ → S.Configuration) (a : ℕ → ℕ → ActualCore S)
          (z : ℕ → ℕ → EquationSpace S) (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle),
          (∀ j, actualFullZeroTrace S «Π₀» V path γ ε C M L B Ω b
            (y j) (a j) (z j) (F j) (W j)) →
          ∃ (H : ℕ → ASDClosedGraph.TwoForm S.bundle) (f : ℕ → PhysicalBodyRead S),
          (∀ j, sameNativeWeakCurvature S (y j) (H j)) ∧
          (∀ j, (fun q => f j q) =ᵐ[S.measure] readOriginalFullCurvature S (H j)) ∧
          (∀ j, (ν : ℝ) * (‖f j‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) ∧
          let h := fun q : NativeP S => actualCompletedHeight disk q.val
          let d := fun (U : ASDClosedGraph.TwoForm S.bundle) q =>
            ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
          let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, d (H j) q ∂S.measure
          ∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η := by
  intro m hm r ha x freq hfreq d₀ hd₀ ν hmargin
  obtain ⟨Δ,hΔ,_,margin⟩ := hmargin
  obtain ⟨r₀, hr₀, hr₁, halt⟩ :=
    an_actual_failure_of_tightness_forces_separated_genuine_flat_comparisons_at_arbitrarily_small_slices.{u}
      m hm r ha hfreq
  let ρ := min r₀ (Δ / (2 * (4 * Real.pi^2 + 1)))
  have hρ : 0 < ρ := lt_min hr₀ (by positivity)
  have hρ₀ : ρ ≤ r₀ := min_le_left _ _
  have hρ₁ : ρ < 1 := hρ₀.trans_lt hr₁
  have hρ₂ : ρ ≤ Δ / (2 * (4 * Real.pi^2 + 1)) := min_le_right _ _
  refine ⟨ρ, hρ, hρ₁, ?_⟩
  intro K disk S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hG hMeasured hNormal hFlat hFrames p hp href hLattice Z value further hZ
  obtain ⟨hνreal, _, _, _, _, _, _, _, lifted⟩ :=
    a_range_of_actual_compatible_birth_covers_stays_below_one_physical_bubble
      m freq hm hfreq d₀ (by omega) (by omega)
  have hν : 0 < ν := Nat.cast_pos.mp (show 0 < (ν : ℝ) from hνreal)
  obtain ⟨_, hcharge, _⟩ :=
    the_actual_escape_uses_the_original_reference_integral_without_a_sector_input
      S hν hG hMeasured hNormal hFlat hFrames
  obtain ⟨D, Ω, htable, henergy⟩ :=
    the_original_forced_body_has_its_actual_global_energy_control
      S hν hG hNormal hFlat hFrames Z value further hZ
  refine ⟨D, Ω, htable, ?_⟩
  intro «Π₀» V path γ ε C M L B b hg₀ hg hb hg₈ hbν hsel y a z F W htrace
  have hg₁ : γ < 1 := ((le_abs_self γ).trans hg).trans_lt hρ₁
  have hdata (j : ℕ) : ∃ (H : ASDClosedGraph.TwoForm S.bundle) (f : PhysicalBodyRead S),
      sameNativeWeakCurvature S (y j) H ∧
      ((fun q => f q) =ᵐ[S.measure] readOriginalFullCurvature S H) ∧
      (1 - γ^2) * (‖f‖^2 / 2) ≤
        4 * Real.pi^2 * (4 * (p : ℝ) * freq^2) + 2 * (1/2 : ℝ)^2 * ‖b‖^2 := by
    obtain ⟨H, κ, f, _, _, _, _, _, hH, hκ, _, hf,
      _, _, _, _, _, _, _, _, _, _, _, _, he, _⟩ :=
      henergy «Π₀» V path γ ε C M L B b (y j) (a j) (z j) (F j) (W j)
        hg₀ hg₁ hsel (htrace j)
    have heq : κ = 4 * (p : ℝ) * freq^2 := ((hcharge (y j) κ).mp hκ).trans href
    rw [heq] at he
    exact ⟨H, f, hH, hf, he⟩
  choose H f hdata' using hdata
  have hH := fun j => (hdata' j).1
  have hf := fun j => (hdata' j).2.1
  have hY := fun j => (hdata' j).2.2
  have hmass := fun j =>
    (lifted p γ ‖b‖ (‖f j‖^2 / 2) hp hg₈ hbν (hY j)).2.1
  refine ⟨H, f, hH, hf, hmass, ?_⟩
  rcases halt S hν hG hMeasured hNormal hFlat hFrames Z value further D Ω htable
    «Π₀» V path γ ε C M L B hsel p b hp (hg.trans hρ₀) (hb.trans hρ₀)
    y a z F W H f htrace hH hf hY with htight | ⟨_, δ, _, hδ, cuts⟩
  · exact htight
  exfalso
  let E := (1 : ℝ) + (8/3 : ℝ) * (C true + C false)
  have hE : 0 < E := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by norm_num) (add_nonneg (hsel true).2.1 (hsel false).2.1))
  let ζ := Δ / (2 * E)
  have hζ : 0 < ζ := by unfold ζ; positivity
  have hEζ : E * ζ = Δ / 2 := by
    unfold ζ
    field_simp [hE.ne']
  obtain ⟨j, t, ht, _, _, _, n, Aₙ, R, _, hA, _, A₀, hrows, _, hupper, hshift⟩ :=
    cuts 0 ζ hζ 0
  let τ : Completion.PositiveTime := ⟨t, zero_lt_one.trans ht⟩
  let Zt := fun e => R.connection e τ ht
  let U := fun (e : Bool) (B₀ : SmoothConnection (ASDGeometry.endKnot (K := K) e)) =>
    ∫ u, inner ℝ (formRows ν (Zt e) u - formRows ν B₀ u)
      (spatialRows ν (Zt e) u - (1/3 : ℝ) • quadraticRows ν (Zt e) B₀ u)
      ∂endBaseVolume K ν e
  let Γ := fun e => U e (S.boundary e) - U e (A₀ e)
  have hpoint : ∃ σ k : ℤ, |σ| ≤ 1 ∧ Γ true - Γ false =
      2 * Real.pi^2 * ((σ : ℝ) * x.phaseAction + 2 * (k : ℝ) / (ν : ℝ)) := by
    apply hLattice A₀ Γ
    intro e
    obtain ⟨hcurv, hgrad, hspatial, hΔ₀, hq, _⟩ := hrows e
    obtain ⟨hβ, hQ₀, _, _, _, hcubic⟩ :=
      the_actual_end_charge_correction_reduces_to_the_flat_cubic_with_square_integrable_minors
        S hνreal hG hFlat (a j n) Aₙ (F j n) hA R e τ ht (A₀ e) hcurv hspatial hΔ₀ hq
    obtain ⟨D₀, ⟨hD, _⟩, _⟩ :=
      the_original_zero_rows_give_the_exact_flat_carrier_zero_gradient_and_unique_prescribed_gauge_test
        hν (V e) (path e t) (A₀ e) hcurv hgrad
    exact ⟨hβ, hQ₀, hcubic, D₀, hD⟩
  let V₀ := 4 * Real.pi ^ 2 * 4 * ((m : ℝ) / 87) * freq ^ 2
  have hreference : 4 * Real.pi^2 * (4 * (p : ℝ) * freq^2) ≤ V₀ := by
    calc
      _ ≤ 4 * Real.pi^2 * (4 * ((m : ℝ) / 87) * freq^2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num))
            (sq_nonneg _)) (by positivity)
      _ = V₀ := by unfold V₀; ring
  have hcap : ‖f j‖^2 / 2 ≤ 4 * Real.pi^2 := by
    have hν₁ : 1 ≤ (ν : ℝ) := by exact_mod_cast (show 1 ≤ ν from hν)
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ ‖f j‖^2 / 2) hν₁).trans
      ((hmass j).trans (mul_le_of_le_one_left (by positivity) (by norm_num)))
  have hcost : ‖f j‖^2 / 2 ≤ V₀ + Δ / 2 :=
    trace_gap hρ hρ₁ hρ₂ hg₀ hg (norm_nonneg b) hb (by positivity) hcap
      ((hY j).trans (add_le_add hreference le_rfl))
  have htotal : |Γ true - Γ false| ≤ V₀ + Δ := by
    change |Γ true - Γ false| < ‖f j‖^2 / 2 + E * ζ at hupper
    linarith only [hupper, hcost, hEζ]
  have hzero : Γ true - Γ false = 0 := by
    refine no_signed_lattice_point_in_the_same_margin (Δ := Δ) (V := V₀) ?_ htotal hpoint
    intro Q s k h₀ hcost hs heq
    have h := margin Q Q 0 (fun _ => 0) s k le_rfl hΔ.le h₀ hcost le_rfl
      (by simp) (by simpa using hΔ.le) hs (by simpa using heq)
    simpa using h.2.2.1
  have hn : δ ≤ |Γ true - Γ false| := by
    simpa [Γ, U, Zt, τ] using hshift 0 0 0 (by norm_num)
  rw [hzero, abs_zero] at hn
  exact (not_le_of_gt hδ) hn

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (r : ParameterInterval m) (ha : r ∈ spectralParameters m),
    let x : SourceSpectralPoint := ⟨m, hm, r, ha⟩
    let freq : ℝ := r
    freq = 2 / (21 * (m : ℝ)) →
    ∀ d₀ : ℕ, (d₀ = 4 ∨ d₀ = 5) →
    let ν := 21 * m * d₀
    (let L := 2 * Real.pi ^ 2 * min x.phaseAction (freq / 30)
      let Λ := fun (σ z : ℤ) =>
        2 * Real.pi ^ 2 * ((σ : ℝ) * x.phaseAction + 2 * (z : ℝ) / (ν : ℝ))
      let V := 4 * Real.pi ^ 2 * 4 * ((m : ℝ) / 87) * freq ^ 2
      ∃ Δ : ℝ, 0 < Δ ∧ V + 4 * Δ ≤ L ∧
      ∀ (T Q P : ℝ) (J : Bool → ℝ) (σ z : ℤ),
        0 ≤ P → P ≤ Δ → 0 ≤ T → T ≤ V + Δ → Q ≤ T → T ≤ Q + P →
        |J true| + |J false| ≤ Δ → |σ| ≤ 1 → Q - J true + J false = Λ σ z →
        σ = 0 ∧ z = 0 ∧ |Q| ≤ |J true| + |J false| ∧
        T ≤ |J true| + |J false| + P ∧
        (∀ (κ j : ℝ) (s k : ℤ), |s| ≤ 1 → |κ| ≤ T + P →
          |j| ≤ Δ → κ - j = Λ s k → s = 0 ∧ k = 0)) →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} (S : ASDSetup.Raw.{u} disk ν freq),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    ActualSourceFrameReads S →
    ∀ p : ℕ, (p : ℝ) ≤ (m : ℝ) / 87 →
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference = 4 * (p : ℝ) * freq^2 →
      (∀ (C : ∀ e : Bool, SmoothConnection (ASDGeometry.endKnot (K := K) e)) (Γ : Bool → ℝ),
        (∀ e : Bool,
          let k := ASDGeometry.endKnot (K := K) e
          let μ := endBaseVolume K ν e
          let β := fun y => formRows ν (C e) y - formRows ν (S.boundary e) y
          let Q := quadraticRows ν (C e) (S.boundary e)
          MemLp β 2 μ ∧ MemLp Q 2 μ ∧
          Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q y) ∂μ) ∧
          ∃ A : FlatConnection k, A.val = C e) →
          ∃ σ z : ℤ, |σ| ≤ 1 ∧ Γ true - Γ false = 2 * Real.pi ^ 2 *
              ((σ : ℝ) * x.phaseAction +
                2 * (z : ℝ) / (ν : ℝ))) →
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0),
    (∀ i q, q ∈ tsupport (Z i).ζ → ¬ ActiveEnd S q) →
    ∃ (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further D Ω ∧
      ∀ («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
        (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ)
        (b : Coefficients),
        0 ≤ γ → |γ| ≤ ρ → ‖b‖ ≤ ρ → |γ| ≤ 1/8 → (ν : ℝ) * ‖b‖^2 ≤ 1 →
        smallSelection γ path ε C M L B →
        ∀ (y : ℕ → S.Configuration) (a : ℕ → ℕ → ActualCore S)
          (z : ℕ → ℕ → EquationSpace S) (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle),
          (∀ j, actualFullZeroTrace S «Π₀» V path γ ε C M L B Ω b
            (y j) (a j) (z j) (F j) (W j)) →
          ∃ (H : ℕ → ASDClosedGraph.TwoForm S.bundle) (f : ℕ → PhysicalBodyRead S),
          (∀ j, sameNativeWeakCurvature S (y j) (H j)) ∧
          (∀ j, (fun q => f j q) =ᵐ[S.measure] readOriginalFullCurvature S (H j)) ∧
          (∀ j, (ν : ℝ) * (‖f j‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) ∧
          let h := fun q : NativeP S => actualCompletedHeight disk q.val
          let d := fun (U : ASDClosedGraph.TwoForm S.bundle) q =>
            ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
          let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, d (H j) q ∂S.measure
          ∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η := the_given_order_has_one_tight_physical_table_for_all_its_small_zero_traces.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheGivenOrderHasOneTightPhysicalTableForAllItsSmallZeroTraces
