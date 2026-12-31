import KnotHolonomy.ProofExecution20261113.OriginalFixedZeroTraceRetainsItsPhysicalPointwiseBounds
import KnotHolonomy.ProofExecution20261113.OriginalSignedEndsCarryTheActualBoundaryPointwiseEstimate
import KnotHolonomy.ProofExecution20261113.OriginalInteriorCatalogueHasItsActualPointwiseSlotBeforeCompletion

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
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
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
open KnotHolonomy.ProofExecution20261113.OriginalFixedZeroTraceRetainsItsPhysicalPointwiseBounds
open KnotHolonomy.ProofExecution20261113.OriginalSignedEndsCarryTheActualBoundaryPointwiseEstimate
open KnotHolonomy.ProofExecution20261113.OriginalInteriorCatalogueHasItsActualPointwiseSlotBeforeCompletion

namespace KnotHolonomy.ProofExecution20261113.OriginalSharpTraceHasItsUniformActualSelfDualBound

universe u

theorem the_same_sharp_body_trace_keeps_its_actual_self_dual_bound_for_all_weak_curvatures :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ Z : ℕ → Atom S, ∃ R : ℕ → ℝ≥0,
      ∀ (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0) (D : ℕ → ℝ≥0)
        (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further D Ω →
      (∃ j₀ : ℕ, ∀ i, R i ≤ further i j₀) →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ («Π₀» : FamilyAt Knot) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
      (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ),
      smallSelection γ path ε C M L B →
      ∀ E : ℝ, 0 ≤ E →
        (∀ (e : Bool) (t : ℝ), 1 < t →
          ∀ A : SmoothConnection (ASDGeometry.endKnot (K := Knot) e),
            ∀ᵐ y ∂endBaseVolume Knot ν e, ‖formRows ν ((V e).gradient (path e t) A) y‖ ≤ E) →
      ∀ (b : Coefficients) (x : S.Configuration) (a : ℕ → ActualCore S)
      (y : ℕ → EquationSpace S) (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
      actualFullZeroTrace S «Π₀» V path γ ε C M L B Ω b x a y F W →
      ∀ H : ASDClosedGraph.TwoForm S.bundle, sameNativeWeakCurvature S x H →
        ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H) q‖ ≤
            C₀ * ‖b‖ + 2 * Real.pi^2 * E := by
  intro Knot disk ν omega S
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let : MeasurableSpace (NativeP S) := borel _
  intro hν hG hN hFlat hFrames Z
  obtain ⟨R, _, hcatalogue⟩ :=
    the_original_interior_catalogue_has_its_pointwise_slot_before_all_connections_and_coefficients
      S hG hFrames Z
  refine ⟨R, ?_⟩
  intro value further D Ω htable hslot
  obtain ⟨C₀, hC₀, hbody⟩ := hcatalogue value further D Ω htable hslot
  refine ⟨C₀, hC₀, ?_⟩
  intro «Π₀» V path γ ε C M L B hsel E hE hgrad b x a y F W htrace
  have hΩ (n : ℕ) : ∀ᵐ q ∂S.measure, ‖Ω (a n) b q‖ ≤ C₀ * ‖b‖ :=
    (hbody (fun _ => a n) b (Ω (a n) b) tendsto_const_nhds).2
  refine the_same_actual_zero_trace_retains_its_pointwise_projection_bound_for_every_weak_representative
    S hν hG hN hFlat hFrames «Π₀» V path γ ε C M L B Ω b x a y F W htrace
    (C₀ * ‖b‖) (2 * Real.pi^2 * E) hΩ ?_
  intro n f z hf hz
  obtain ⟨_, Rn, _, _, _, hLift, hSlices, _⟩ := htrace.2 n
  exact the_actual_uncut_end_read_has_the_pointwise_bound_of_the_original_boundary_gradient
    S hG «Π₀» V path γ ε C M L B hsel E hE hgrad
    (a n) Rn (F n) (W n) f z hLift hSlices hf hz

end KnotHolonomy.ProofExecution20261113.OriginalSharpTraceHasItsUniformActualSelfDualBound
