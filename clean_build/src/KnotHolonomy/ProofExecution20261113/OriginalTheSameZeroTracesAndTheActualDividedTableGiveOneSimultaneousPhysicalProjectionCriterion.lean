import KnotHolonomy.ProofExecution20261113.OriginalEveryZeroTraceAllowsSimultaneousDiagonalActualCurvatureControl
import KnotHolonomy.ProofExecution20261113.OriginalTheActualSharpTableOfPhysicalAtomsAdmitsEveryBoundedAlignedObservationOnOneFullMeasureSet
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorAtomHasAUniformPhysicalPointwiseBound
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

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
set_option maxRecDepth 40000
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 4096
open scoped Matrix Matrix.Norms.Elementwise
open OriginalEveryZeroTraceAllowsSimultaneousDiagonalActualCurvatureControl OriginalTheActualSharpTableOfPhysicalAtomsAdmitsEveryBoundedAlignedObservationOnOneFullMeasureSet
open OriginalCompactInteriorAtomHasAUniformPhysicalPointwiseBound
set_option maxHeartbeats 70000000
set_option synthInstance.maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameZeroTracesAndTheActualDividedTableGiveOneSimultaneousPhysicalProjectionCriterion

universe u

theorem all_late_choices_on_the_same_rows_pass_aligned_atoms_and_timed_terms_to_the_weak_projected_curvature :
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
    ∀ («Π₀» : FamilyAt Knot) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
      (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ)
      (b : Coefficients) (x : ℕ → S.Configuration) (a : ℕ → ℕ → ActualCore S)
      (y : ℕ → ℕ → EquationSpace S)
      (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
      (H : ℕ → ASDClosedGraph.TwoForm S.bundle),
      (∀ j, actualFullZeroTrace S «Π₀» V path γ ε C M L B Ω b
        (x j) (a j) (y j) (F j) (W j)) →
      (∀ j, sameNativeWeakCurvature S (x j) (H j)) →
      ∀ δ : ℕ → ℝ, (∀ j, 0 < δ j) →
        ∃ N : ℕ → ℕ, ∀ k : ℕ → ℕ, (∀ j, N j ≤ k j) →
          (∀ j, dist (actualCoreOf S (a j (k j))) (x j) < δ j) ∧
          let a₀ := fun n => a n (k n)
          let W₀ := fun n => W n (k n)
          let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
          let read := readOriginalFullCurvature S
          ∃ (A : ℕ → ASDConfiguration.SmoothSU2Connection S.bundle)
            (T : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
            (U : ∀ n, EndRestrictionOutput S (coreConnection S (a₀ n))),
          (∀ n, (A n).val.val = coreConnection S (a₀ n)) ∧
          (∀ n i, fixedPhysicalAtomRead S (Z i) (A n) (T n i)) ∧
          (∀ n i q, q ∉ tsupport (Z i).ζ → T n i q = 0) ∧
          (∀ n, actualTimedLift S «Π₀» V path (coreConnection S (a₀ n)) (U n) (W₀ n)) ∧
          ∀ᵐ q ∂S.measure,
            ∀ (J : ℕ → ActualReadVector →L[ℝ] Matrix2) (d : ℝ),
            0 ≤ d → (∀ n v, ‖J n v‖ ≤ d * ‖v‖) →
            (∀ i, CauchySeq (fun n => J n (readOriginalFullCurvature S (T n i) q))) →
            CauchySeq (fun n => J n (read (plus (W₀ n)) q)) →
            CauchySeq (fun n => J n (read (plus (H n)) q)) := by
  classical
  intro Knot disk ν omega S
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let : MeasurableSpace (NativeP S) := borel _
  intro hν hG hN hFlat hFrames Z
  have hbudget (i : ℕ) : ∃ C : ℝ≥0,
      ∀ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (T : ASDClosedGraph.TwoForm S.bundle),
      fixedPhysicalAtomRead S (Z i) A T →
      ∀ q, ‖readOriginalFullCurvature S T q‖ ≤ (C : ℝ) :=
    the_same_actual_compact_interior_atom_is_bounded_pointwise_before_the_connection_is_chosen
      S hG hFrames (Z i)
  choose R hR using hbudget
  refine ⟨R, ?_⟩
  intro value further D Ω htable hslot «Π₀» V path γ ε C M L B b x a y F W H
    htrace hH δ hδ
  obtain ⟨N, hlate⟩ :=
    all_sufficiently_far_core_choices_have_vanishing_pointwise_total_error_for_the_actual_sequence
      S hν hG hN hFlat hFrames «Π₀» V path γ ε C M L B Ω b x a y F W H
      htrace hH δ hδ
  refine ⟨N, ?_⟩
  intro k hk
  obtain ⟨hdist, hresidual⟩ := hlate k hk
  let a₀ := fun n => a n (k n)
  let W₀ := fun n => W n (k n)
  let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
  let read := readOriginalFullCurvature S
  obtain ⟨A, T, hA, hT, hsupp, hpass⟩ :=
    the_same_actual_table_passes_all_aligned_observations_of_the_atoms_to_the_projected_weak_error
      S Z value further D Ω htable R hR hslot a₀ b
  have hlift (n : ℕ) :
      ∃ U : EndRestrictionOutput S (coreConnection S (a₀ n)),
        actualTimedLift S «Π₀» V path (coreConnection S (a₀ n)) U (W₀ n) := by
    obtain ⟨_, U, _, _, _, hU, _⟩ := (htrace n).2 (k n)
    exact ⟨U, hU⟩
  choose U hU using hlift
  refine ⟨hdist, A, T, U, hA, hT, hsupp, hU, ?_⟩
  filter_upwards [hpass, hresidual] with q hq herr
  intro J d hd hJ hatom htimed
  exact (hq J d hd hJ hatom).2
    (fun n => read (plus (H n)) q) (fun n => read (plus (W₀ n)) q)
    herr htimed

end KnotHolonomy.ProofExecution20261113.OriginalTheSameZeroTracesAndTheActualDividedTableGiveOneSimultaneousPhysicalProjectionCriterion
