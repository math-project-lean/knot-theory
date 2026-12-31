import KnotHolonomy.ProofExecution20261113.OriginalAUniformlyBoundedMovingObservationPreservesTheDividedSeriesAtAlmostEveryPoint
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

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
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalAUniformlyBoundedMovingObservationPreservesTheDividedSeriesAtAlmostEveryPoint
set_option maxRecDepth 34000
set_option maxHeartbeats 37000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualSharpTableOfPhysicalAtomsAdmitsEveryBoundedAlignedObservationOnOneFullMeasureSet

universe u

theorem the_same_actual_table_passes_all_aligned_observations_of_the_atoms_to_the_projected_weak_error :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further D Ω →
      ∀ (R : ℕ → ℝ≥0),
        (∀ i (A : ASDConfiguration.SmoothSU2Connection S.bundle) (T : ASDClosedGraph.TwoForm S.bundle),
          fixedPhysicalAtomRead S (Z i) A T → ∀ q, ‖readOriginalFullCurvature S T q‖ ≤ (R i : ℝ)) →
        (∃ j₀ : ℕ, ∀ i, R i ≤ further i j₀) →
        ∀ (a : ℕ → ActualCore S) (b : Coefficients),
          ∃ (A : ℕ → ASDConfiguration.SmoothSU2Connection S.bundle)
            (T : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle),
          (∀ n, (A n).val.val = coreConnection S (a n)) ∧
          (∀ n i, fixedPhysicalAtomRead S (Z i) (A n) (T n i)) ∧
          (∀ n i q, q ∉ tsupport (Z i).ζ → T n i q = 0) ∧
          ∀ᵐ q ∂S.measure,
            ∀ (J : ℕ → ActualReadVector →L[ℝ] Matrix2) (d : ℝ),
            0 ≤ d → (∀ n v, ‖J n v‖ ≤ d * ‖v‖) →
            (∀ i, CauchySeq (fun n => J n (readOriginalFullCurvature S (T n i) q))) →
            CauchySeq (fun n => J n (Ω (a n) b q)) ∧
            ∀ U W : ℕ → ActualReadVector,
              Tendsto (fun n => U n + (Ω (a n) b q + W n)) atTop (𝓝 0) →
              CauchySeq (fun n => J n (W n)) →
              CauchySeq (fun n => J n (U n)) := by
  intro Knot disk ν omega S
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let : MeasurableSpace (NativeP S) := borel _
  intro Z value further D Ω htable R hbound hslot a b
  obtain ⟨j₀, hj⟩ := hslot
  let tame := withActualGeometricValue D further
  let c := fixedDivisor value tame
  have hrow (i : ℕ) : (R i : ℝ) ≤ (tame i (j₀ + 1) : ℝ) := by
    change (R i : ℝ) ≤ (further i j₀ : ℝ)
    exact NNReal.coe_le_coe.mpr (hj i)
  obtain ⟨C, hC, hc, hbudget⟩ :=
    same_fixed_body_divisor_has_its_physical_value_budget (fun i => (R i : ℝ))
      value tame (j₀ + 1) (fun i => (R i).coe_nonneg) hrow
  have hstage (n : ℕ) :
      ∃ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (T : ℕ → ASDClosedGraph.TwoForm S.bundle) (H : ℕ → PhysicalBodyRead S),
        A.val.val = coreConnection S (a n) ∧
        (∀ i, fixedPhysicalAtomRead S (Z i) A (T i)) ∧
        (∀ i q, q ∉ tsupport (Z i).ζ → T i q = 0) ∧
        (∀ i, ∀ᵐ q ∂S.measure, H i q = readOriginalFullCurvature S (T i) q) ∧
        HasSum (fun i => (b i / c i) • H i) (Ω (a n) b) := by
    obtain ⟨A, T, H, hA, hT, _hsd, hsupp, heq, hsum, _rest⟩ :=
      htable.2.2 (a n)
    exact ⟨A, T, H, hA, hT, hsupp, heq, hsum b⟩
  choose A T H hA hT hsupp heq hsum using hstage
  refine ⟨A, T, hA, hT, hsupp, ?_⟩
  have hH (n i : ℕ) : ∀ᵐ q ∂S.measure, ‖H n i q‖ ≤ C * c i := by
    filter_upwards [heq n i] with q hq
    rw [hq]
    exact (hbound i (A n) (T n i) (hT n i) q).trans
      ((div_le_iff₀ (hc i)).mp (hbudget i))
  have hsim : ∀ᵐ q ∂S.measure, ∀ n i,
      H n i q = readOriginalFullCurvature S (T n i) q :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr (heq n)
  have hreads :=
    a_single_full_measure_set_suffices_for_all_uniformly_bounded_moving_reads_of_the_divided_series
      (G := Matrix2) S.measure c b H (fun n => Ω (a n) b) C hC hc hH hsum
  filter_upwards [hsim, hreads] with q hq hread
  intro J d hd hJ hatom
  refine hread J d hd hJ ?_
  intro i
  have he : (fun n => J n (H n i q)) =
      (fun n => J n (readOriginalFullCurvature S (T n i) q)) := by
    funext n
    rw [hq n i]
  rw [he]
  exact hatom i

end KnotHolonomy.ProofExecution20261113.OriginalTheActualSharpTableOfPhysicalAtomsAdmitsEveryBoundedAlignedObservationOnOneFullMeasureSet
