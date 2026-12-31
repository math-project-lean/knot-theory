import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorAtomHasAUniformPhysicalPointwiseBound
import KnotHolonomy.ProofExecution20261113.OriginalSharpBodyEnvelopeSurvivesTheSameDivisorAndCompletion

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorAtomHasAUniformPhysicalPointwiseBound
open KnotHolonomy.ProofExecution20261113.OriginalSharpBodyEnvelopeSurvivesTheSameDivisorAndCompletion

namespace KnotHolonomy.ProofExecution20261113.OriginalInteriorCatalogueHasItsActualPointwiseSlotBeforeCompletion

universe u

theorem the_original_interior_catalogue_has_its_pointwise_slot_before_all_connections_and_coefficients :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.GeometryConditions →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ Z : ℕ → Atom S, ∃ R : ℕ → ℝ≥0,
      (∀ i (A : ASDConfiguration.SmoothSU2Connection S.bundle) (T : ASDClosedGraph.TwoForm S.bundle),
        fixedPhysicalAtomRead S (Z i) A T → ∀ q, ‖readOriginalFullCurvature S T q‖ ≤ (R i : ℝ)) ∧
      ∀ (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0) (D : ℕ → ℝ≥0)
        (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S Z value further D Ω →
        (∃ j₀ : ℕ, ∀ i, R i ≤ further i j₀) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℕ → ActualCore S) (b : Coefficients) (d : PhysicalBodyRead S),
          Tendsto (fun n => Ω (a n) b) atTop (𝓝 d) →
          (∀ n, ∀ᵐ q ∂S.measure, ‖Ω (a n) b q‖ ≤ C * ‖b‖) ∧
          (∀ᵐ q ∂S.measure, ‖d q‖ ≤ C * ‖b‖) := by
  classical
  intro Knot disk ν omega S
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let : MeasurableSpace (NativeP S) := borel _
  intro hG hFrames Z
  have hmajor (i : ℕ) :=
    the_same_actual_compact_interior_atom_is_bounded_pointwise_before_the_connection_is_chosen
      S hG hFrames (Z i)
  choose R hR using hmajor
  refine ⟨R, hR, ?_⟩
  intro value further D Ω htable hslot
  exact the_same_sharp_body_table_retains_its_uniform_actual_pointwise_budget_after_completion
    S Z value further D Ω htable R hR hslot

end KnotHolonomy.ProofExecution20261113.OriginalInteriorCatalogueHasItsActualPointwiseSlotBeforeCompletion
