import KnotHolonomy.ProofExecution20261113.OriginalOneActualTraceSampleSuppliesEverySignedBandTest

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
open OriginalOneActualTraceSampleSuppliesEverySignedBandTest

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryActualSlabSelectsOneChargeCompatibleWitness

universe u

/-- The density is the actual sample energy. The same relation works on
every band and retains both signed corrections at the selected time. -/
theorem every_actual_slab_selects_one_charge_compatible_witness :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∀ («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
        (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ),
        (∀ e, 0 ≤ C e) → (∀ e, 0 ≤ M e) →
        ∀ phase : ℝ,
        (∀ (C₀ : ∀ e : Bool, SmoothConnection (ASDGeometry.endKnot (K := K) e))
          (Γ : Bool → ℝ),
          (∀ e : Bool,
            let k := ASDGeometry.endKnot (K := K) e
            let μ := endBaseVolume K ν e
            let β := fun y => formRows ν (C₀ e) y - formRows ν (S.boundary e) y
            let Q₀ := quadraticRows ν (C₀ e) (S.boundary e)
            MemLp β 2 μ ∧ MemLp Q₀ 2 μ ∧
            Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q₀ y) ∂μ) ∧
            ∃ A₀ : FlatConnection k, A₀.val = C₀ e) →
          ∃ σ z : ℤ, |σ| ≤ 1 ∧ Γ true - Γ false = 2 * Real.pi ^ 2 *
              ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ))) →
        ∀ (Ω : ActualCore S → Coefficients → PhysicalBodyRead S) (b : Coefficients)
          (x : S.Configuration) (a : ℕ → ActualCore S) (y : ℕ → EquationSpace S)
          (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          actualFullZeroTrace S «Π₀» V path γ ε C M L B Ω b x a y F W →
          ∀ n : ℕ,
            let h := fun q : NativeP S => actualCompletedHeight disk q.val
            let T := fun t : ℝ => ∫ q in {q | t ≤ h q},
              ‖readOriginalFullCurvature S (F n) q‖^2 / (2 : ℝ) ∂S.measure
            let Q := fun t : ℝ => 4 * Real.pi^2 *
              (∫ q in {q | t ≤ h q},
                ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric (F n) q ∂S.measure)
            ∀ r : ℝ, 3 ≤ r →
            ∃ f : ∀ e, ℝ × EndBase K e → ℝ,
            ∃ R : ∀ e, ℝ → Lp Triples 2 (endBaseVolume K ν e) → Prop,
              (∀ e, Integrable (f e) (uncutRealTimeProduct K ν e)) ∧
              (∀ e, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)), 1 < t →
                ∃ U : Lp Triples 2 (endBaseVolume K ν e), R e t U ∧
                  ∀ᵐ y ∂endBaseVolume K ν e, ‖U y‖^2 ≤ f e (t,y)) ∧
              let D := fun e (s : ℝ) => ∫ y, f e (s,y) ∂endBaseVolume K ν e
              (∫ s in Ioc r (r + 1), D false s + D true s) = T r - T (r + 1) ∧
              ∀ t ∈ Ioc r (r + 1),
                ∀ U : ∀ e, Lp Triples 2 (endBaseVolume K ν e),
                  (∀ e, R e t (U e)) → (∀ e, ‖U e‖ < ε e) →
                  ∃ J : Bool → ℝ, (∀ e, |J e| ≤ 8/3 * C e * ‖U e‖^2) ∧
                    ∃ σ z : ℤ, |σ| ≤ 1 ∧ Q t - J true + J false = 2 * Real.pi ^ 2 *
                      ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ)) := by
  intro K disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hν hG hMeasured hNormal hFlat hFrames c hc «Π₀» V path γ ε C M L B
    hC hM phase hLattice Ω b x a y F W htrace n h T Q r hr
  obtain ⟨R, hi, hRows, hBands, hJoint⟩ :=
    one_actual_trace_sample_supplies_every_signed_band_test
      S hν hG hMeasured hNormal hFlat hFrames c hc «Π₀» V path γ ε C M L B
      hC hM phase hLattice Ω b x a y F W htrace n
  let f := fun e (p : ℝ × EndBase K e) =>
    ‖readOriginalFullCurvature S (F n) (c e (endTimeCylinder K e p)).val‖^2 / (2 : ℝ)
  refine ⟨f, R, hi, hRows, ?_⟩
  intro D
  refine ⟨hBands r hr, ?_⟩
  intro t ht
  have htr : 2 < t := lt_trans (by norm_num : (2 : ℝ) < 3) (hr.trans_lt ht.1)
  exact hJoint t htr

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∀ («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
        (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ),
        (∀ e, 0 ≤ C e) → (∀ e, 0 ≤ M e) →
        ∀ phase : ℝ,
        (∀ (C₀ : ∀ e : Bool, SmoothConnection (ASDGeometry.endKnot (K := K) e))
          (Γ : Bool → ℝ),
          (∀ e : Bool,
            let k := ASDGeometry.endKnot (K := K) e
            let μ := endBaseVolume K ν e
            let β := fun y => formRows ν (C₀ e) y - formRows ν (S.boundary e) y
            let Q₀ := quadraticRows ν (C₀ e) (S.boundary e)
            MemLp β 2 μ ∧ MemLp Q₀ 2 μ ∧
            Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q₀ y) ∂μ) ∧
            ∃ A₀ : FlatConnection k, A₀.val = C₀ e) →
          ∃ σ z : ℤ, |σ| ≤ 1 ∧ Γ true - Γ false = 2 * Real.pi ^ 2 *
              ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ))) →
        ∀ (Ω : ActualCore S → Coefficients → PhysicalBodyRead S) (b : Coefficients)
          (x : S.Configuration) (a : ℕ → ActualCore S) (y : ℕ → EquationSpace S)
          (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          actualFullZeroTrace S «Π₀» V path γ ε C M L B Ω b x a y F W →
          ∀ n : ℕ,
            let h := fun q : NativeP S => actualCompletedHeight disk q.val
            let T := fun t : ℝ => ∫ q in {q | t ≤ h q},
              ‖readOriginalFullCurvature S (F n) q‖^2 / (2 : ℝ) ∂S.measure
            let Q := fun t : ℝ => 4 * Real.pi^2 *
              (∫ q in {q | t ≤ h q},
                ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric (F n) q ∂S.measure)
            ∀ r : ℝ, 3 ≤ r →
            ∃ f : ∀ e, ℝ × EndBase K e → ℝ,
            ∃ R : ∀ e, ℝ → Lp Triples 2 (endBaseVolume K ν e) → Prop,
              (∀ e, Integrable (f e) (uncutRealTimeProduct K ν e)) ∧
              (∀ e, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)), 1 < t →
                ∃ U : Lp Triples 2 (endBaseVolume K ν e), R e t U ∧
                  ∀ᵐ y ∂endBaseVolume K ν e, ‖U y‖^2 ≤ f e (t,y)) ∧
              let D := fun e (s : ℝ) => ∫ y, f e (s,y) ∂endBaseVolume K ν e
              (∫ s in Ioc r (r + 1), D false s + D true s) = T r - T (r + 1) ∧
              ∀ t ∈ Ioc r (r + 1),
                ∀ U : ∀ e, Lp Triples 2 (endBaseVolume K ν e),
                  (∀ e, R e t (U e)) → (∀ e, ‖U e‖ < ε e) →
                  ∃ J : Bool → ℝ, (∀ e, |J e| ≤ 8/3 * C e * ‖U e‖^2) ∧
                    ∃ σ z : ℤ, |σ| ≤ 1 ∧ Q t - J true + J false = 2 * Real.pi ^ 2 *
                      ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ)) := every_actual_slab_selects_one_charge_compatible_witness.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryActualSlabSelectsOneChargeCompatibleWitness
