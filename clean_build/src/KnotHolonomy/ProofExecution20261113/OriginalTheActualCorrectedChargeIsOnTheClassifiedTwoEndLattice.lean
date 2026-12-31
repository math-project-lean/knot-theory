import KnotHolonomy.ProofExecution20261113.OriginalTheTwoSignedCutsUseOnlyTheSmallActualSliceCorrections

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
open OriginalTheTwoSignedCutsUseOnlyTheSmallActualSliceCorrections

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualCorrectedChargeIsOnTheClassifiedTwoEndLattice

universe u

theorem the_actual_corrected_charge_is_on_the_classified_two_end_lattice :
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
        ∀ phase : ℝ,
        (∀ (C₀ : ∀ e : Bool, SmoothConnection (ASDGeometry.endKnot (K := Knot) e))
          (Γ : Bool → ℝ),
          (∀ e : Bool,
            let k := ASDGeometry.endKnot (K := Knot) e
            let μ := endBaseVolume Knot ν e
            let β := fun y => formRows ν (C₀ e) y - formRows ν (S.boundary e) y
            let Q₀ := quadraticRows ν (C₀ e) (S.boundary e)
            MemLp β 2 μ ∧ MemLp Q₀ 2 μ ∧
            Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q₀ y) ∂μ) ∧
            ∃ A₀ : FlatConnection k, A₀.val = C₀ e) →
          ∃ σ z : ℤ, |σ| ≤ 1 ∧ Γ true - Γ false = 2 * Real.pi ^ 2 *
              ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ))) →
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
            ∃ J : Bool → ℝ, (∀ e, |J e| ≤ 8/3 * C e * ‖U e‖^2) ∧
              ∃ σ z : ℤ, |σ| ≤ 1 ∧ Q t - J true + J false = 2 * Real.pi ^ 2 *
                ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ)) := by
  intro Knot disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hν hGeom hMeasured hNormal hFlat hFrames h c hc a A H hproto R
    «Π₀» V path ε C M L B hC hM phase hLattice κ Q
  have hCuts :=
    the_two_signed_cuts_use_only_the_small_actual_slice_corrections
      S hν hGeom hMeasured hNormal hFlat hFrames c hc a A H hproto R
      «Π₀» V path ε C M L B hC hM
  filter_upwards [hCuts] with t hCut
  intro ht Z U hInputs hSmall
  obtain ⟨J, C₀, Γ, hBound, hCubic, hSigned⟩ := hCut ht U hInputs hSmall
  obtain ⟨σ, z, hσ, hCharge⟩ := hLattice C₀ Γ hCubic
  exact ⟨J, hBound, σ, z, hσ, hSigned.trans hCharge⟩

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
        ∀ phase : ℝ,
        (∀ (C₀ : ∀ e : Bool, SmoothConnection (ASDGeometry.endKnot (K := Knot) e))
          (Γ : Bool → ℝ),
          (∀ e : Bool,
            let k := ASDGeometry.endKnot (K := Knot) e
            let μ := endBaseVolume Knot ν e
            let β := fun y => formRows ν (C₀ e) y - formRows ν (S.boundary e) y
            let Q₀ := quadraticRows ν (C₀ e) (S.boundary e)
            MemLp β 2 μ ∧ MemLp Q₀ 2 μ ∧
            Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q₀ y) ∂μ) ∧
            ∃ A₀ : FlatConnection k, A₀.val = C₀ e) →
          ∃ σ z : ℤ, |σ| ≤ 1 ∧ Γ true - Γ false = 2 * Real.pi ^ 2 *
              ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ))) →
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
            ∃ J : Bool → ℝ, (∀ e, |J e| ≤ 8/3 * C e * ‖U e‖^2) ∧
              ∃ σ z : ℤ, |σ| ≤ 1 ∧ Q t - J true + J false = 2 * Real.pi ^ 2 *
                ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ)) := the_actual_corrected_charge_is_on_the_classified_two_end_lattice.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualCorrectedChargeIsOnTheClassifiedTwoEndLattice
