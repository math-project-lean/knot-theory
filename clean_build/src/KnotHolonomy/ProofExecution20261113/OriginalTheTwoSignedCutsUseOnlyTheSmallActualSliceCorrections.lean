import KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreUsesItsLiteralOneFormInTheTwoSignedCuts
import KnotHolonomy.ProofExecution20261113.OriginalSignedCutIsTheDifferenceOfTheTwoActualBoundaryIntegrals
import KnotHolonomy.ProofExecution20261113.OriginalSmallSpatialRowsControlTheirActualFlatRelativeChernIntegral
import KnotHolonomy.ProofExecution20261113.OriginalActualEndCorrectionIsTheTrueFlatCubicOnEachPhysicalSlice
import KnotHolonomy.ProofExecution20261113.OriginalSmallSliceComparisonDeterminesItsTrueFlatConnectionAndFullHolonomy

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
set_option backward.isDefEq.respectTransparency false
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux
open OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option synthInstance.maxHeartbeats 3000000
set_option synthInstance.maxSize 8800
set_option backward.isDefEq.respectTransparency.types false
open OriginalSmoothCoreUsesItsLiteralOneFormInTheTwoSignedCuts
open OriginalSignedCutIsTheDifferenceOfTheTwoActualBoundaryIntegrals
open OriginalSmallSpatialRowsControlTheirActualFlatRelativeChernIntegral
open OriginalActualEndCorrectionIsTheTrueFlatCubicOnEachPhysicalSlice
open OriginalSmallSliceComparisonDeterminesItsTrueFlatConnectionAndFullHolonomy

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoSignedCutsUseOnlyTheSmallActualSliceCorrections

universe u

-- Keep the flat carrier and the estimate on the very same comparison connection.
private theorem small_comparison_with_flat_carrier
    {K : Representative} {ν : ℕ} (hν : 0 < ν)
    {P₀ : WeightedFamily K} (V : SmoothGradientOutput ν P₀)
    (π₀ : Perturbation) (Z : SmoothConnection K)
    (ε C M L B : ℝ) (U G : Lp Triples 2 (patchedConeMeasure K (ν : ℝ)))
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hInputs : sliceAnalyticInputs V π₀ Z ε C M L B U G)
    (hSmall : ‖U‖ < ε) :
    ∃ A₀ : SmoothConnection K,
      let μ := patchedConeMeasure K (ν : ℝ)
      let δ := fun y => formRows ν Z y - formRows ν A₀ y
      let q := quadraticRows ν Z A₀
      let j := fun y => inner ℝ (δ y) (spatialRows ν Z y - (1/3 : ℝ) • q y)
      (∀ y, spatialRows ν A₀ y = 0) ∧
      MemLp (spatialRows ν Z) 2 μ ∧
      MemLp δ 2 μ ∧ MemLp q 2 μ ∧
      |∫ y, j y ∂μ| ≤ 8/3 * C * ‖U‖^2 ∧
      ∃ F : FlatConnection K, F.val = A₀ := by
  have hRows : MemLp (spatialRows ν Z) 2 (patchedConeMeasure K (ν : ℝ)) :=
    MemLp.ae_eq hInputs.1 (Lp.memLp U)
  obtain ⟨A₀, hZero, hGrad, hδ, hq, _, _, _, hj⟩ :=
    the_same_actual_small_spatial_rows_control_the_flat_relative_cubic_integral
      V π₀ Z ε C M L B U G hC hM hInputs hSmall
  obtain ⟨F, ⟨hVal, _, _⟩, _⟩ :=
    the_original_zero_rows_give_the_exact_flat_carrier_zero_gradient_and_unique_prescribed_gauge_test
      hν V π₀ A₀ hZero hGrad
  exact ⟨A₀, hZero, hRows, hδ, hq, hj, F, hVal⟩

-- On one end the complete boundary integral splits into the small part
-- and a cubic depending only on the two flat connections.
private theorem one_physical_correction :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    0 < ν → S.GeometryConditions → S.BoundaryIsFlat →
    ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (H : ASDClosedGraph.TwoForm S.bundle), sameNativeSmoothPrototype S a A H →
    ∀ (R : EndRestrictionOutput S (coreConnection S a))
      (e : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val),
      let k := ASDGeometry.endKnot (K := Knot) e
      let μ := endBaseVolume Knot ν e
      let Z := R.connection e r hr
      let b := S.boundary e
      let j := fun (D : SmoothConnection k) y =>
        inner ℝ (formRows ν Z y - formRows ν D y)
          (spatialRows ν Z y - (1/3 : ℝ) • quadraticRows ν Z D y)
      ∀ {P₀ : WeightedFamily k} (V : SmoothGradientOutput ν P₀)
        (π₀ : Perturbation) (ε C M L B : ℝ) (U : Lp Triples 2 μ),
        0 ≤ C → 0 ≤ M →
        (∃ G, sliceAnalyticInputs V π₀ Z ε C M L B U G) → ‖U‖ < ε →
        ∃ (J : ℝ) (A₀ : SmoothConnection k) (Γ : ℝ),
          let β := fun y => formRows ν A₀ y - formRows ν b y
          let Q₀ := quadraticRows ν A₀ b
          |J| ≤ 8/3 * C * ‖U‖^2 ∧
          (MemLp β 2 μ ∧ MemLp Q₀ 2 μ ∧
            Γ = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q₀ y) ∂μ) ∧
            ∃ F : FlatConnection k, F.val = A₀) ∧
          (∫ y, j b y ∂μ) - J = Γ := by
  intro Knot disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro hν hGeom hFlat a A H hproto R e r hr k μ Z b j P₀ V π₀ ε C M L B U hC hM hG hSmall
  obtain ⟨G, hInputs⟩ := hG
  obtain ⟨A₀, hZero, hRows, hδ, hq, hBound, hCarrier⟩ :=
    small_comparison_with_flat_carrier hν V π₀ Z ε C M L B U G hC hM hInputs hSmall
  obtain ⟨hβ, hQ₀, _, _, _, hDiff⟩ :=
    the_actual_end_charge_correction_reduces_to_the_flat_cubic_with_square_integrable_minors
      S (Nat.cast_pos.mpr hν) hGeom hFlat a A H hproto R e r hr A₀ hZero hRows hδ hq
  let J := ∫ y, j A₀ y ∂μ
  let Γ := (∫ y, j b y ∂μ) - J
  exact ⟨J, A₀, Γ, hBound, ⟨hβ, hQ₀, hDiff, hCarrier⟩, rfl⟩

private theorem signed_boundary_integrals :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let h := fun p : NativeP S => actualCompletedHeight disk p.val
    ∀ (c : ∀ e : Bool, NativeEndCylinder Knot e ≃ₜ ↥(nativeEndRegion S.completion e)),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (H : ASDClosedGraph.TwoForm S.bundle), sameNativeSmoothPrototype S a A H →
      ∀ (R : EndRestrictionOutput S (coreConnection S a)),
        let κ := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric H
        let Q := fun t : ℝ => 4 * Real.pi^2 * (∫ q in {q | t ≤ h q}, κ q ∂S.measure)
        ∀ᵐ t : ℝ, ∀ ht : 2 < t,
          let Z := fun e => R.connection e
            ⟨t, lt_trans (by norm_num : (0 : ℝ) < 2) ht⟩
            (lt_trans (by norm_num : (1 : ℝ) < 2) ht)
          let j := fun (e : Bool) (y : EndBase Knot e) =>
            inner ℝ (formRows ν (Z e) y - formRows ν (S.boundary e) y)
              (spatialRows ν (Z e) y - (1/3 : ℝ) • quadraticRows ν (Z e) (S.boundary e) y)
          Q t = (∫ y, j true y ∂endBaseVolume Knot ν true) -
                (∫ y, j false y ∂endBaseVolume Knot ν false) := by
  intro Knot disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hν hGeom hMeasured hNormal hFlat hFrames h c hc a A H hproto R κ Q
  have hCuts :=
    (every_actual_core_reads_its_own_literal_one_form_in_the_two_signed_end_cuts
      S hν hGeom hMeasured hNormal hFlat hFrames c hc a H hproto.2.2).2.2
  filter_upwards [hCuts] with t htCut
  intro ht Z j
  have ht₁ : 1 < t := lt_trans (by norm_num : (1 : ℝ) < 2) ht
  have hSigns :=
    (the_actual_signed_smooth_cut_is_the_outgoing_integral_minus_the_incoming_integral
      S hν hGeom hNormal hFlat hFrames c hc a A H hproto R t ht₁).2
  exact (htCut ht).trans hSigns

theorem the_two_signed_cuts_use_only_the_small_actual_slice_corrections :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let h := fun p : NativeP S => actualCompletedHeight disk p.val
    ∀ (c : ∀ e : Bool, NativeEndCylinder Knot e ≃ₜ ↥(nativeEndRegion S.completion e)),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (H : ASDClosedGraph.TwoForm S.bundle), sameNativeSmoothPrototype S a A H →
      ∀ (R : EndRestrictionOutput S (coreConnection S a)),
      ∀ («Π₀» : FamilyAt Knot) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
        (path : Bool → ℝ → Perturbation) (ε C M L B : Bool → ℝ),
        (∀ e, 0 ≤ C e) → (∀ e, 0 ≤ M e) →
        let κ := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric H
        let Q := fun t : ℝ => 4 * Real.pi^2 * (∫ q in {q | t ≤ h q}, κ q ∂S.measure)
        ∀ᵐ t : ℝ, ∀ ht : 2 < t,
          let Z := fun e => R.connection e
            ⟨t, lt_trans (by norm_num : (0 : ℝ) < 2) ht⟩
            (lt_trans (by norm_num : (1 : ℝ) < 2) ht)
          ∀ (U : ∀ e, Lp Triples 2 (endBaseVolume Knot ν e)),
            (∀ e, ∃ G, sliceAnalyticInputs (V e) (path e t) (Z e)
              (ε e) (C e) (M e) (L e) (B e) (U e) G) →
            (∀ e, ‖U e‖ < ε e) →
            ∃ (J : Bool → ℝ)
              (C₀ : ∀ e, SmoothConnection (ASDGeometry.endKnot (K := Knot) e))
              (Γ : Bool → ℝ),
              (∀ e, |J e| ≤ 8/3 * C e * ‖U e‖^2) ∧
              (∀ e,
                let μ := endBaseVolume Knot ν e
                let β := fun y => formRows ν (C₀ e) y - formRows ν (S.boundary e) y
                let Q₀ := quadraticRows ν (C₀ e) (S.boundary e)
                MemLp β 2 μ ∧ MemLp Q₀ 2 μ ∧
                Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q₀ y) ∂μ) ∧
                ∃ F : FlatConnection (ASDGeometry.endKnot (K := Knot) e), F.val = C₀ e) ∧
              Q t - J true + J false = Γ true - Γ false := by
  intro Knot disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hν hGeom hMeasured hNormal hFlat hFrames h c hc a A H hproto R
    «Π₀» V path ε C M L B hC hM κ Q
  have hCuts := signed_boundary_integrals
    S hν hGeom hMeasured hNormal hFlat hFrames c hc a A H hproto R
  filter_upwards [hCuts] with t hCut
  intro ht Z U hInputs hSmall
  let r : Completion.PositiveTime := ⟨t, lt_trans (by norm_num : (0 : ℝ) < 2) ht⟩
  have hr : 1 < r.val := lt_trans (by norm_num : (1 : ℝ) < 2) ht
  let D := fun (e : Bool) (y : EndBase Knot e) =>
    inner ℝ (formRows ν (Z e) y - formRows ν (S.boundary e) y)
      (spatialRows ν (Z e) y - (1/3 : ℝ) • quadraticRows ν (Z e) (S.boundary e) y)
  let I := fun e => ∫ y, D e y ∂endBaseVolume Knot ν e
  have hSigned : Q t = I true - I false := hCut ht
  have hSide (e : Bool) :
      ∃ (J : ℝ) (A₀ : SmoothConnection (ASDGeometry.endKnot (K := Knot) e)) (Γ : ℝ),
        let μ := endBaseVolume Knot ν e
        let β := fun y => formRows ν A₀ y - formRows ν (S.boundary e) y
        let Q₀ := quadraticRows ν A₀ (S.boundary e)
        |J| ≤ 8/3 * C e * ‖U e‖^2 ∧
        (MemLp β 2 μ ∧ MemLp Q₀ 2 μ ∧
          Γ = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q₀ y) ∂μ) ∧
          ∃ F : FlatConnection (ASDGeometry.endKnot (K := Knot) e), F.val = A₀) ∧
        I e - J = Γ :=
    one_physical_correction S hν hGeom hFlat a A H hproto R e r hr
      (V e) (path e t) (ε e) (C e) (M e) (L e) (B e) (U e)
      (hC e) (hM e) (hInputs e) (hSmall e)
  choose J C₀ Γ hBoth using hSide
  refine ⟨J, C₀, Γ, fun e => (hBoth e).1, fun e => (hBoth e).2.1, ?_⟩
  have hOut : I true - J true = Γ true := (hBoth true).2.2
  have hIn : I false - J false = Γ false := (hBoth false).2.2
  calc
    Q t - J true + J false =
        (I true - I false) - J true + J false := by rw [hSigned]
    _ = (I true - J true) - (I false - J false) := by ring
    _ = Γ true - Γ false := congrArg₂ (· - ·) hOut hIn

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let h := fun p : NativeP S => actualCompletedHeight disk p.val
    ∀ (c : ∀ e : Bool, NativeEndCylinder Knot e ≃ₜ ↥(nativeEndRegion S.completion e)),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (H : ASDClosedGraph.TwoForm S.bundle), sameNativeSmoothPrototype S a A H →
      ∀ (R : EndRestrictionOutput S (coreConnection S a)),
      ∀ («Π₀» : FamilyAt Knot) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
        (path : Bool → ℝ → Perturbation) (ε C M L B : Bool → ℝ),
        (∀ e, 0 ≤ C e) → (∀ e, 0 ≤ M e) →
        let κ := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric H
        let Q := fun t : ℝ => 4 * Real.pi^2 * (∫ q in {q | t ≤ h q}, κ q ∂S.measure)
        ∀ᵐ t : ℝ, ∀ ht : 2 < t,
          let Z := fun e => R.connection e
            ⟨t, lt_trans (by norm_num : (0 : ℝ) < 2) ht⟩
            (lt_trans (by norm_num : (1 : ℝ) < 2) ht)
          ∀ (U : ∀ e, Lp Triples 2 (endBaseVolume Knot ν e)),
            (∀ e, ∃ G, sliceAnalyticInputs (V e) (path e t) (Z e)
              (ε e) (C e) (M e) (L e) (B e) (U e) G) →
            (∀ e, ‖U e‖ < ε e) →
            ∃ (J : Bool → ℝ)
              (C₀ : ∀ e, SmoothConnection (ASDGeometry.endKnot (K := Knot) e))
              (Γ : Bool → ℝ),
              (∀ e, |J e| ≤ 8/3 * C e * ‖U e‖^2) ∧
              (∀ e,
                let μ := endBaseVolume Knot ν e
                let β := fun y => formRows ν (C₀ e) y - formRows ν (S.boundary e) y
                let Q₀ := quadraticRows ν (C₀ e) (S.boundary e)
                MemLp β 2 μ ∧ MemLp Q₀ 2 μ ∧
                Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q₀ y) ∂μ) ∧
                ∃ F : FlatConnection (ASDGeometry.endKnot (K := Knot) e), F.val = C₀ e) ∧
              Q t - J true + J false = Γ true - Γ false := the_two_signed_cuts_use_only_the_small_actual_slice_corrections.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoSignedCutsUseOnlyTheSmallActualSliceCorrections
