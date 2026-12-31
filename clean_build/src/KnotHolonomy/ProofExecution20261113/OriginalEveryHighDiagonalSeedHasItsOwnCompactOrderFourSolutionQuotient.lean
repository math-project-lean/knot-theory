import KnotHolonomy.ProofExecution20261113.OriginalZeroCarriersAndFourthPowerComparisonSupplyUnforcedSlices
import KnotHolonomy.ProofExecution20261113.OriginalTheSameClosedGraphIsTheEntireUnforcedSharpZeroTrace
import KnotHolonomy.ProofExecution20261113.OriginalActualTraceLimitsAndClosedSaturatedReturnsGiveBothCompactQuotients
import KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceIsSaturatedInItsOrdinaryGaugeCharts
import KnotHolonomy.ProofExecution20261113.OriginalClassifiedChargedEscapeHasSmallCommonTimesInEveryFarBand
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredAdmissionFromItsPublishedDomainSuppliers

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Function MeasureTheory Manifold Bundle Module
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
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open scoped Matrix Matrix.Norms.Elementwise Classical
attribute [local instance] LieRing.ofAssociativeRing
open KnotHolonomy.Family.KnotComplement
open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
open OriginalPerturbationUncutGradientMeasure
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 64000
set_option maxHeartbeats 240000000
set_option synthInstance.maxSize 5600
set_option synthInstance.maxHeartbeats 4500000

open TopologicalSpace Topology
open OriginalSignedSliceNormReadsTheActualSpatialAndTemporalRows
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalWeakGaugeOrbitsSeparateEveryActualRestrictedQuotient
open OriginalFullZeroTraceIsSaturatedInItsOrdinaryGaugeCharts
open OriginalActualTraceLimitsAndClosedSaturatedReturnsGiveBothCompactQuotients

open OriginalASDMeasuredAdmissionFromCompactWeakJets (EndFrameMeasurable)
open OriginalASDMeasuredAdmissionFromItsPublishedDomainSuppliers

open KnotHolonomy.ProofExecution20261113.OriginalTheSameClosedGraphIsTheEntireUnforcedSharpZeroTrace
open KnotHolonomy.ProofExecution20261113.OriginalZeroCarriersAndFourthPowerComparisonSupplyUnforcedSlices
open private OriginalFlatSliceEstimate the_two_actual_zero_families_keep_their_series_after_every_reweighting
  an_actual_empty_loop_atom_is_available_before_the_configuration_is_chosen from
  KnotHolonomy.ProofExecution20261113.OriginalZeroCarriersAndFourthPowerComparisonSupplyUnforcedSlices

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryHighDiagonalSeedHasItsOwnCompactOrderFourSolutionQuotient

universe u

/-- A direct specialization of B5824's tables. The equivalences and
the limit below refer to the original graph completions, with order
and reference fixed. Nothing is asserted about a different order. -/
private theorem the_unforced_member_of_the_same_tables_makes_the_original_solution_quotient_compact :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.GeometryConditions → Measured S → ActualFlatNormalConvention S →
    S.BoundaryIsFlat → ActualSourceFrameReads S →
    ASDClosedGraph.OriginalPDEAgreementGoal S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) →
    (∀ e, OriginalFlatSliceEstimate (ASDGeometry.endKnot (K := K) e) ν (S.boundary e) 4) →
    ∀ ρ : ℝ, 0 < ρ →
    (∀ (P₀ : CobordismPerturbations.Data K)
      (VP : ∀ e, SmoothGradientOutput ν (P₀.family e)), P₀.CutoffConditions →
      (∀ e i, ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ < 1 ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ →
        ((P₀.family e).generator i).disk_density.density z = 0) →
    ∀ (initial : ℕ → ℕ → ℝ≥0),
    ∃ (Q : FamilyAt K) (T₀ : Bool → Perturbation →L[ℝ] Perturbation)
      (VQ : ∀ e, SmoothGradientOutput ν (Q e)),
      (∀ e : Bool, let P := P₀.family e
        let R := Q e
        let T := T₀ e
        R.generator = P.generator ∧
        (∀ i, P.weight i ≤ R.weight i) ∧
        ‖T‖ ≤ 1 ∧
        (∀ p i, coefficient P (T p) i = coefficient R p i) ∧
        (∀ p A, seriesValue P (T p) A = seriesValue R p A) ∧
        (∀ p A, (VQ e).gradient p A = (VP e).gradient (T p) A) ∧
        (∀ (i : ℕ) (A : SmoothConnection (ASDGeometry.endKnot (K := K) e)),
          (VQ e).gradient (lp.single 1 i (R.weight i)) A =
            (VP e).gradient (lp.single 1 i (P.weight i)) A) ∧
        (∀ j, ∃ b : ℕ, ∀ i, b ≤ i → (initial i j : ℝ) ≤ R.weight i) ∧
        ∀ (p : Perturbation) (A : SmoothConnection (ASDGeometry.endKnot (K := K) e)),
          ∀ᵐ y ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) e) (ν : ℝ),
            ‖formRows ν ((VQ e).gradient p A) y‖ ≤ 2 * ‖p‖) ∧
    ∀ (Z : ℕ → Atom S) (old : ℕ → ℕ → ℝ≥0),
    ∃ further : ℕ → ℕ → ℝ≥0,
      (∀ a, ∃ b, ∀ i, further i b = old i a) ∧
    ∀ (value : ℕ → ℝ≥0) (C₄ : Set (Completion.Ambient d)), IsCompact C₄ →
      (∀ i, ∀ a ∈ originalWholeLoopImage S (Z i), a.val ∈ C₄) →
      (∀ i q, q ∈ tsupport (Z i).ζ → ¬ ActiveEnd S q) →
      ∃ (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S Z value further D Ω ∧
        ∀ (transition : Bool → Perturbation)
          (γ : ℝ) (ε C M L B₁ : Bool → ℝ) (b : Coefficients),
        let P : CobordismPerturbations.Data K :=
          ⟨Q, (fun _ => 0), transition, P₀.cutoff, P₀.bump⟩
        let V := VQ
        let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
        P.CutoffConditions ∧ P.fixed = (fun _ => 0) ∧
        let X : Set S.Configuration := {x | ∃ (a : ℕ → ActualCore S) (z : ℕ → EquationSpace S)
          (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          actualFullZeroTrace S P.family V path γ ε C M L B₁ Ω b x a z F W}
        0 ≤ γ → |γ| ≤ ρ → ‖b‖ ≤ ρ → |γ| ≤ 1/8 → (ν : ℝ) * ‖b‖^2 ≤ 1 → smallSelection γ path ε C M L B₁ →
        ∀ y : ℕ → S.Configuration, (∀ j, y j ∈ X) →
        ∃ (φ : ℕ → ℕ) (z₀ : ℕ → S.Configuration) (zlim : S.Configuration),
          StrictMono φ ∧ (∀ n, S.Equivalent (y (φ n)) (z₀ n)) ∧
          (∀ n, z₀ n ∈ X) ∧ zlim ∈ X ∧ Tendsto z₀ atTop (𝓝 zlim)) →
    let X : Set S.Configuration := {x | ASDClosedGraph.IsSolution S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) x}
    (∀ x ∈ X, ∀ y, S.Equivalent x y → y ∈ X) ∧
    (∀ y : ℕ → S.Configuration, (∀ j, y j ∈ X) →
        ∃ (φ : ℕ → ℕ) (z₀ : ℕ → S.Configuration) (zlim : S.Configuration),
          StrictMono φ ∧ (∀ n, S.Equivalent (y (φ n)) (z₀ n)) ∧
          (∀ n, z₀ n ∈ X) ∧ zlim ∈ X ∧ Tendsto z₀ atTop (𝓝 zlim)) ∧
    (∀ y : ℕ → S.Solution,
      ∃ (φ : ℕ → ℕ) (z₀ : ℕ → S.Solution) (zlim : S.Solution),
        StrictMono φ ∧ (∀ n, S.Equivalent (y (φ n)).val (z₀ n).val) ∧
        Tendsto z₀ atTop (𝓝 zlim)) ∧
    (let R := fun a b : S.Solution => S.Equivalent a.val b.val
     IsOpenQuotientMap (Quot.mk R) ∧ CompactSpace S.ModuliCoequalizer ∧
     T2Space S.ModuliCoequalizer ∧ SecondCountableTopology S.ModuliCoequalizer ∧
     IsClosedEmbedding (toAmbient S X)) := by
  intro K d ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hG hM hNormal hFlat hFrames hPDE hcmp ρ hρ tables X
  obtain ⟨ε, C, M, common⟩ :=
    the_same_original_closed_graph_is_the_entire_unforced_sharp_zero_trace
      S hG hNormal hFlat hFrames hPDE hcmp
  obtain ⟨P₀, VP, hcut, hdisk, hSeries⟩ :=
    the_two_actual_zero_families_keep_their_series_after_every_reweighting K ν
  obtain ⟨Q, T₀, VQ, hQ, atoms⟩ := tables P₀ VP hcut hdisk (fun _ _ => 0)
  obtain ⟨Z, hEmpty, hZ⟩ := an_actual_empty_loop_atom_is_available_before_the_configuration_is_chosen S hG
  obtain ⟨further, _, tab⟩ := atoms Z (fun _ _ => 0)
  obtain ⟨D, Ω, htable, choices⟩ := tab (fun _ => 0) ∅ isCompact_empty hEmpty hZ
  obtain ⟨_, _, seq⟩ := choices (fun _ => 0) 0 ε C M (fun _ => 0) (fun _ => 0) 0
  let P : CobordismPerturbations.Data K :=
    ⟨Q, (fun _ => 0), (fun _ => 0), P₀.cutoff, P₀.bump⟩
  have hP (e : Bool) : SeriesAnalyticGoal (P.family e) := hSeries e (Q e) (hQ e).1
  have hpath (e : Bool) (t : ℝ) : timePath P e t = 0 := by simp [timePath, P]
  obtain ⟨hsel, hEq⟩ := common P VQ hP hpath
  have hsame := hEq Z (fun _ => 0) further D Ω hZ htable
  have hSat : ∀ x ∈ X, ∀ y, S.Equivalent x y → y ∈ X := by
    unfold X
    rw [← hsame]
    exact the_same_actual_full_zero_trace_is_saturated_under_every_original_equivalence
      S hG.metric.1 hG hM Z (fun _ => 0) further D Ω htable
        P.family VQ (timePath P) 0 ε C M (fun _ => 0) (fun _ => 0) 0
  have hseq : ∀ y : ℕ → S.Configuration, (∀ j, y j ∈ X) →
        ∃ (φ : ℕ → ℕ) (z₀ : ℕ → S.Configuration) (zlim : S.Configuration),
          StrictMono φ ∧ (∀ n, S.Equivalent (y (φ n)) (z₀ n)) ∧
          (∀ n, z₀ n ∈ X) ∧ zlim ∈ X ∧ Tendsto z₀ atTop (𝓝 zlim) := by
    unfold X
    rw [← hsame]
    exact seq le_rfl (by simpa only [abs_zero] using hρ.le)
      (by simpa only [norm_zero] using hρ.le) (by norm_num) (by simp) hsel
  refine ⟨hSat, hseq, ?_,
    (the_same_actual_trace_limits_give_the_low_quotient_and_every_closed_saturated_return_quotient.{u,0}
      S hG hM X hSat hseq).1⟩
  intro y
  obtain ⟨φ, z₀, zlim, hφ, heq, hz, hlim, ht⟩ :=
    hseq (fun j => (y j).val) (fun j => (y j).property)
  exact ⟨φ, fun n => ⟨z₀ n, hz n⟩, ⟨zlim, hlim⟩, hφ, heq, tendsto_subtype_rng.mpr ht⟩

/-- In B5824 the first input is the entire tables component, literally.
T can be any of the higher orders in the second component. Its end
geometry, native end connection, weight and delta remain unchanged. -/
theorem every_high_diagonal_seed_has_its_own_compact_original_order_four_solution_quotient :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {freq : ℝ}
    (p : ℕ) (bd : ASDReference.BoundaryConnections (K := K)) (ρ : ℝ), 0 < ρ →
    (∀ S : ASDSetup.Raw.{u} d ν freq,
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.boundary = bd → S.GeometryConditions → Measured S → ActualFlatNormalConvention S →
    ActualSourceFrameReads S → S.order = 4 →
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference = 4 * (p : ℝ) * freq^2 →
    ∀ (P₀ : CobordismPerturbations.Data K)
      (VP : ∀ e, SmoothGradientOutput ν (P₀.family e)), P₀.CutoffConditions →
      (∀ e i, ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ < 1 ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ →
        ((P₀.family e).generator i).disk_density.density z = 0) →
    ∀ (initial : ℕ → ℕ → ℝ≥0),
    ∃ (Q : FamilyAt K) (T₀ : Bool → Perturbation →L[ℝ] Perturbation)
      (VQ : ∀ e, SmoothGradientOutput ν (Q e)),
      (∀ e : Bool, let P := P₀.family e
        let R := Q e
        let T := T₀ e
        R.generator = P.generator ∧
        (∀ i, P.weight i ≤ R.weight i) ∧
        ‖T‖ ≤ 1 ∧
        (∀ p i, coefficient P (T p) i = coefficient R p i) ∧
        (∀ p A, seriesValue P (T p) A = seriesValue R p A) ∧
        (∀ p A, (VQ e).gradient p A = (VP e).gradient (T p) A) ∧
        (∀ (i : ℕ) (A : SmoothConnection (ASDGeometry.endKnot (K := K) e)),
          (VQ e).gradient (lp.single 1 i (R.weight i)) A =
            (VP e).gradient (lp.single 1 i (P.weight i)) A) ∧
        (∀ j, ∃ b : ℕ, ∀ i, b ≤ i → (initial i j : ℝ) ≤ R.weight i) ∧
        ∀ (p : Perturbation) (A : SmoothConnection (ASDGeometry.endKnot (K := K) e)),
          ∀ᵐ y ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) e) (ν : ℝ),
            ‖formRows ν ((VQ e).gradient p A) y‖ ≤ 2 * ‖p‖) ∧
    ∀ (Z : ℕ → Atom S) (old : ℕ → ℕ → ℝ≥0),
    ∃ further : ℕ → ℕ → ℝ≥0,
      (∀ a, ∃ b, ∀ i, further i b = old i a) ∧
    ∀ (value : ℕ → ℝ≥0) (C₄ : Set (Completion.Ambient d)), IsCompact C₄ →
      (∀ i, ∀ a ∈ originalWholeLoopImage S (Z i), a.val ∈ C₄) →
      (∀ i q, q ∈ tsupport (Z i).ζ → ¬ ActiveEnd S q) →
      ∃ (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S Z value further D Ω ∧
        ∀ (transition : Bool → Perturbation)
          (γ : ℝ) (ε C M L B₁ : Bool → ℝ) (b : Coefficients),
        let P : CobordismPerturbations.Data K :=
          ⟨Q, (fun _ => 0), transition, P₀.cutoff, P₀.bump⟩
        let V := VQ
        let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
        P.CutoffConditions ∧ P.fixed = (fun _ => 0) ∧
        let X : Set S.Configuration := {x | ∃ (a : ℕ → ActualCore S) (z : ℕ → EquationSpace S)
          (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          actualFullZeroTrace S P.family V path γ ε C M L B₁ Ω b x a z F W}
        0 ≤ γ → |γ| ≤ ρ → ‖b‖ ≤ ρ → |γ| ≤ 1/8 → (ν : ℝ) * ‖b‖^2 ≤ 1 → smallSelection γ path ε C M L B₁ →
        ∀ y : ℕ → S.Configuration, (∀ j, y j ∈ X) →
        ∃ (φ : ℕ → ℕ) (z₀ : ℕ → S.Configuration) (zlim : S.Configuration),
          StrictMono φ ∧ (∀ n, S.Equivalent (y (φ n)) (z₀ n)) ∧
          (∀ n, z₀ n ∈ X) ∧ zlim ∈ X ∧ Tendsto z₀ atTop (𝓝 zlim)) →
    (∀ e, OriginalFlatSliceEstimate (ASDGeometry.endKnot (K := K) e) ν (bd e) 4) →
    ∀ T : ASDSetup.Raw.{u} d ν freq, T.boundary = bd →
    T.GeometryConditions → ASDNormalConventions.PositiveNormalConvention T →
    T.BoundaryIsFlat → ActualSourceFrameReads T → EndFrameMeasurable T →
    ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference = 4 * (p : ℝ) * freq^2 →
    let S : ASDSetup.Raw.{u} d ν freq := { T with order := 4 }
    S.GeometryConditions ∧ Measured S ∧ ActualFlatNormalConvention S ∧
    S.BoundaryIsFlat ∧ ActualSourceFrameReads S ∧
    S.OriginalAdmissionOutput ∧ S.GaugeComparisonOutput ∧
    let X : Set S.Configuration := {x | ASDClosedGraph.IsSolution S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) x}
    (∀ x ∈ X, ∀ y, S.Equivalent x y → y ∈ X) ∧
    (∀ y : ℕ → S.Configuration, (∀ j, y j ∈ X) →
        ∃ (φ : ℕ → ℕ) (z₀ : ℕ → S.Configuration) (zlim : S.Configuration),
          StrictMono φ ∧ (∀ n, S.Equivalent (y (φ n)) (z₀ n)) ∧
          (∀ n, z₀ n ∈ X) ∧ zlim ∈ X ∧ Tendsto z₀ atTop (𝓝 zlim)) ∧
    (∀ y : ℕ → S.Solution,
      ∃ (φ : ℕ → ℕ) (z₀ : ℕ → S.Solution) (zlim : S.Solution),
        StrictMono φ ∧ (∀ n, S.Equivalent (y (φ n)).val (z₀ n).val) ∧
        Tendsto z₀ atTop (𝓝 zlim)) ∧
    (let R := fun a b : S.Solution => S.Equivalent a.val b.val
     IsOpenQuotientMap (Quot.mk R) ∧ CompactSpace S.ModuliCoequalizer ∧
     T2Space S.ModuliCoequalizer ∧ SecondCountableTopology S.ModuliCoequalizer ∧
     IsClosedEmbedding (toAmbient S X)) := by
  intro K d ν freq p bd ρ hρ tables hcmp T hbd hG hN hFlat hF hEnd hk S
  have hg : S.GeometryConditions :=
    ⟨le_rfl, hG.metric, hG.volume, hG.ambient_smooth, hG.ambient_su2,
      hG.parallelReduction, hG.angular, hG.normalReference, hG.ends,
      hG.atlasReduction, hG.coverConnection⟩
  have hm : Measured S := ⟨hF, hEnd⟩
  have hn : ActualFlatNormalConvention S := hN
  obtain ⟨hadm, hcomparison, _⟩ :=
    the_same_original_measured_raw_admits_its_domain_gauge_and_quotient
      S hG.metric.1 hg hN hFlat hF hEnd
  have he : ∀ e, OriginalFlatSliceEstimate (ASDGeometry.endKnot (K := K) e)
      ν (S.boundary e) 4 := by
    rw [show S.boundary = bd from hbd]
    exact hcmp
  refine ⟨hg, hm, hn, hFlat, hF, hadm, hcomparison, ?_⟩
  exact the_unforced_member_of_the_same_tables_makes_the_original_solution_quotient_compact
    S hg hm hn hFlat hF hadm.unperturbed.weakPDE he ρ hρ
      (tables S hbd hg hm hn hF rfl hk)

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {freq : ℝ}
    (p : ℕ) (bd : ASDReference.BoundaryConnections (K := K)) (ρ : ℝ), 0 < ρ →
    (∀ S : ASDSetup.Raw.{u} d ν freq,
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.boundary = bd → S.GeometryConditions → Measured S → ActualFlatNormalConvention S →
    ActualSourceFrameReads S → S.order = 4 →
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference = 4 * (p : ℝ) * freq^2 →
    ∀ (P₀ : CobordismPerturbations.Data K)
      (VP : ∀ e, SmoothGradientOutput ν (P₀.family e)), P₀.CutoffConditions →
      (∀ e i, ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ < 1 ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ →
        ((P₀.family e).generator i).disk_density.density z = 0) →
    ∀ (initial : ℕ → ℕ → ℝ≥0),
    ∃ (Q : FamilyAt K) (T₀ : Bool → Perturbation →L[ℝ] Perturbation)
      (VQ : ∀ e, SmoothGradientOutput ν (Q e)),
      (∀ e : Bool, let P := P₀.family e
        let R := Q e
        let T := T₀ e
        R.generator = P.generator ∧
        (∀ i, P.weight i ≤ R.weight i) ∧
        ‖T‖ ≤ 1 ∧
        (∀ p i, coefficient P (T p) i = coefficient R p i) ∧
        (∀ p A, seriesValue P (T p) A = seriesValue R p A) ∧
        (∀ p A, (VQ e).gradient p A = (VP e).gradient (T p) A) ∧
        (∀ (i : ℕ) (A : SmoothConnection (ASDGeometry.endKnot (K := K) e)),
          (VQ e).gradient (lp.single 1 i (R.weight i)) A =
            (VP e).gradient (lp.single 1 i (P.weight i)) A) ∧
        (∀ j, ∃ b : ℕ, ∀ i, b ≤ i → (initial i j : ℝ) ≤ R.weight i) ∧
        ∀ (p : Perturbation) (A : SmoothConnection (ASDGeometry.endKnot (K := K) e)),
          ∀ᵐ y ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) e) (ν : ℝ),
            ‖formRows ν ((VQ e).gradient p A) y‖ ≤ 2 * ‖p‖) ∧
    ∀ (Z : ℕ → Atom S) (old : ℕ → ℕ → ℝ≥0),
    ∃ further : ℕ → ℕ → ℝ≥0,
      (∀ a, ∃ b, ∀ i, further i b = old i a) ∧
    ∀ (value : ℕ → ℝ≥0) (C₄ : Set (Completion.Ambient d)), IsCompact C₄ →
      (∀ i, ∀ a ∈ originalWholeLoopImage S (Z i), a.val ∈ C₄) →
      (∀ i q, q ∈ tsupport (Z i).ζ → ¬ ActiveEnd S q) →
      ∃ (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S Z value further D Ω ∧
        ∀ (transition : Bool → Perturbation)
          (γ : ℝ) (ε C M L B₁ : Bool → ℝ) (b : Coefficients),
        let P : CobordismPerturbations.Data K :=
          ⟨Q, (fun _ => 0), transition, P₀.cutoff, P₀.bump⟩
        let V := VQ
        let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
        P.CutoffConditions ∧ P.fixed = (fun _ => 0) ∧
        let X : Set S.Configuration := {x | ∃ (a : ℕ → ActualCore S) (z : ℕ → EquationSpace S)
          (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          actualFullZeroTrace S P.family V path γ ε C M L B₁ Ω b x a z F W}
        0 ≤ γ → |γ| ≤ ρ → ‖b‖ ≤ ρ → |γ| ≤ 1/8 → (ν : ℝ) * ‖b‖^2 ≤ 1 → smallSelection γ path ε C M L B₁ →
        ∀ y : ℕ → S.Configuration, (∀ j, y j ∈ X) →
        ∃ (φ : ℕ → ℕ) (z₀ : ℕ → S.Configuration) (zlim : S.Configuration),
          StrictMono φ ∧ (∀ n, S.Equivalent (y (φ n)) (z₀ n)) ∧
          (∀ n, z₀ n ∈ X) ∧ zlim ∈ X ∧ Tendsto z₀ atTop (𝓝 zlim)) →
    (∀ e, OriginalFlatSliceEstimate (ASDGeometry.endKnot (K := K) e) ν (bd e) 4) →
    ∀ T : ASDSetup.Raw.{u} d ν freq, T.boundary = bd →
    T.GeometryConditions → ASDNormalConventions.PositiveNormalConvention T →
    T.BoundaryIsFlat → ActualSourceFrameReads T → EndFrameMeasurable T →
    ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference = 4 * (p : ℝ) * freq^2 →
    let S : ASDSetup.Raw.{u} d ν freq := { T with order := 4 }
    S.GeometryConditions ∧ Measured S ∧ ActualFlatNormalConvention S ∧
    S.BoundaryIsFlat ∧ ActualSourceFrameReads S ∧
    S.OriginalAdmissionOutput ∧ S.GaugeComparisonOutput ∧
    let X : Set S.Configuration := {x | ASDClosedGraph.IsSolution S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) x}
    (∀ x ∈ X, ∀ y, S.Equivalent x y → y ∈ X) ∧
    (∀ y : ℕ → S.Configuration, (∀ j, y j ∈ X) →
        ∃ (φ : ℕ → ℕ) (z₀ : ℕ → S.Configuration) (zlim : S.Configuration),
          StrictMono φ ∧ (∀ n, S.Equivalent (y (φ n)) (z₀ n)) ∧
          (∀ n, z₀ n ∈ X) ∧ zlim ∈ X ∧ Tendsto z₀ atTop (𝓝 zlim)) ∧
    (∀ y : ℕ → S.Solution,
      ∃ (φ : ℕ → ℕ) (z₀ : ℕ → S.Solution) (zlim : S.Solution),
        StrictMono φ ∧ (∀ n, S.Equivalent (y (φ n)).val (z₀ n).val) ∧
        Tendsto z₀ atTop (𝓝 zlim)) ∧
    (let R := fun a b : S.Solution => S.Equivalent a.val b.val
     IsOpenQuotientMap (Quot.mk R) ∧ CompactSpace S.ModuliCoequalizer ∧
     T2Space S.ModuliCoequalizer ∧ SecondCountableTopology S.ModuliCoequalizer ∧
     IsClosedEmbedding (toAmbient S X)) := every_high_diagonal_seed_has_its_own_compact_original_order_four_solution_quotient.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryHighDiagonalSeedHasItsOwnCompactOrderFourSolutionQuotient
