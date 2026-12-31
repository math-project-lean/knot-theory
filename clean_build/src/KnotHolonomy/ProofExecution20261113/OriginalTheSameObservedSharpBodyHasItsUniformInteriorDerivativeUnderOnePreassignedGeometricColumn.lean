import KnotHolonomy.ProofExecution20261113.OriginalBufferedLimitsAcrossTheSupportGiveOneHolderColumnBeforeAllTheActualGauges
import KnotHolonomy.ProofExecution20261113.OriginalOneFurtherColumnControlsTheActualSharpBodySumAndItsHolderDerivativeAfterAllPointwiseObservations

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
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalAUniformlyBoundedMovingObservationPreservesTheDividedSeriesAtAlmostEveryPoint
set_option maxRecDepth 34000
set_option maxHeartbeats 37000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
open OriginalTheSameDividedColumnSeriesPreservesBothHolderStepsAndTheActualPointwiseLimit

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (coreConnection)
open OriginalBufferedLimitsAcrossTheSupportGiveOneHolderColumnBeforeAllTheActualGauges OriginalOneFurtherColumnControlsTheActualSharpBodySumAndItsHolderDerivativeAfterAllPointwiseObservations
set_option maxHeartbeats 261000000
set_option maxRecDepth 80000
set_option synthInstance.maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameObservedSharpBodyHasItsUniformInteriorDerivativeUnderOnePreassignedGeometricColumn

universe u

theorem the_buffered_limits_from_the_actual_physical_atoms_give_one_differentiable_representative_for_the_fixed_body :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    ∀ (Z : ℕ → Atom S)
      {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (K : Set E) (support : ℕ → Set E) (budget : ℕ → ℝ≥0)
      (allowed : ℕ → ℝ → Prop → (ℕ → E → F) → Prop),
    IsCompact K →
    let control := fun (W : Set E) (p : ℝ) (nextStep : Prop) (L : ℝ) (f : E → F) =>
      (∀ x ∈ W, ‖f x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
        ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    (∀ i, ∀ x ∈ K, x ∉ support i →
      ∃ r : ℝ, 0 < r ∧
        ∀ (p : ℝ) (nextStep : Prop) (Y : ℕ → E → F), allowed i p nextStep Y →
          ∀ y ∈ Metric.ball x r, ∀ m, Y m y = 0) →
    (∀ i, ∀ x ∈ K ∩ support i, ∃ r L : ℝ, 0 < r ∧ 0 < L ∧
      ∀ (p : ℝ), 0 < p → p ≤ 1 → ∀ (nextStep : Prop) (Y : ℕ → E → F),
        allowed i p nextStep Y →
        ∃ f : E → F,
          (∀ y ∈ Metric.ball x r, Tendsto (fun m => Y m y) atTop (𝓝 (f y))) ∧
          control (Metric.ball x r) p nextStep L f) →
    ∃ R : ℕ → ℝ≥0, (∀ i, budget i ≤ R i) ∧
    ∀ (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (B : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further B Ω →
      (∃ j₀ : ℕ, ∀ i, R i ≤ further i j₀) →
      ∀ b : Coefficients, ∃ C : ℝ, 0 < C ∧
      ∀ w : ℕ → ℕ → ActualCore S,
        ∃ (A : ℕ → ℕ → ASDConfiguration.SmoothSU2Connection S.bundle)
          (T : ℕ → ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle),
        (∀ n m, (A n m).val.val = coreConnection S (w n m)) ∧
        (∀ n m i, fixedPhysicalAtomRead S (Z i) (A n m) (T n m i)) ∧
        (∀ n m i q, q ∉ tsupport (Z i).ζ → T n m i q = 0) ∧
        ∀ (p : ℝ), 0 < p → p ≤ 1 → ∀ (nextStep : Prop)
          (q : E → NativeP S) (J : ℕ → ℕ → E → ActualReadVector →L[ℝ] F),
          let Y := fun n i m x => J n m x (readOriginalFullCurvature S (T n m i) (q x))
          (∀ n i, allowed i p nextStep (Y n i)) →
          (∀ n i m, ∀ x ∈ K, ‖Y n i m x‖ ≤ budget i) →
          let c := fixedDivisor value (withActualGeometricValue B further)
          let f := fun n i x => limUnder atTop (fun m => Y n i m x)
          let L := fun n x => ∑' i, (b i / c i) • f n i x
          (∀ n i, ∀ x ∈ K, Tendsto (fun m => Y n i m x) atTop (𝓝 (f n i x))) ∧
          (∀ n, control (interior K) p nextStep C (L n)) ∧
          ∀ᵐ a ∂S.measure, ∀ x ∈ K, q x = a → ∀ n,
            Tendsto (fun m => J n m x (Ω (w n m) b a)) atTop (𝓝 (L n x)) := by
  intro Knot disk ν omega S
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let : MeasurableSpace (NativeP S) := borel _
  intro Z E F _ _ _ _ _ K support budget allowed hK control hoff hon
  -- Each constant is uniform over the entire class of observations.
  have hlocal (i : ℕ) :=
    one_column_controls_the_actual_pointwise_limit_and_its_derivative_after_support_and_patch_gluing
      K (support i) hK (allowed i) (hoff i) (hon i)
  choose D hD hlimits using hlocal
  let R : ℕ → ℝ≥0 := fun i => max (budget i) ⟨D i, (hD i).le⟩
  have hbudget (i : ℕ) : budget i ≤ R i := le_max_left _ _
  have hDle (i : ℕ) : D i ≤ (R i : ℝ) :=
    NNReal.coe_le_coe.mpr (show (⟨D i, (hD i).le⟩ : ℝ≥0) ≤ R i from le_max_right _ _)
  refine ⟨R, hbudget, ?_⟩
  intro value further B Ω htable hslot b
  obtain ⟨C, hC, hseries, hphysical⟩ :=
    the_actual_sharp_body_table_has_the_same_observed_limit_and_derivative_with_the_original_fixed_divisor
      (E := E) (F := F) S Z value further B Ω htable R hslot b
  refine ⟨C, hC, ?_⟩
  intro w
  have hrow (n : ℕ) := hphysical (w n)
  choose A T hA hT hsupp hae using hrow
  refine ⟨A, T, hA, hT, hsupp, ?_⟩
  -- The exceptional set depends on the chosen core sequences only.
  have hsim := ae_all_iff.mpr hae
  intro p hp hp1 step q J Y hallowed hbound c f L
  have hinput (n i : ℕ) := hlimits i p hp hp1 step (Y n i) (hallowed n i)
  have ht (n i : ℕ) (x : E) (hx : x ∈ K) :
      Tendsto (fun m => Y n i m x) atTop (𝓝 (f n i x)) :=
    (hinput n i).1 x hx
  have hscale (i : ℕ) (x y : E) :
      D i * dist x y ^ p ≤ (R i : ℝ) * dist x y ^ p :=
    mul_le_mul_of_nonneg_right (hDle i) (Real.rpow_nonneg dist_nonneg _)
  have hcontrol (n i : ℕ) : control K p step (R i : ℝ) (f n i) := by
    have hbase : control K p step (D i) (f n i) := (hinput n i).2.2
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact (hbase.1 x hx).trans (hDle i)
    · intro x hx y hy
      exact (hbase.2.1 x hx y hy).trans (hscale i x y)
    · intro hstep
      obtain ⟨hderiv, hinc⟩ := hbase.2.2 hstep
      constructor
      · intro x hx
        exact ⟨(hderiv x hx).1, (hderiv x hx).2.trans (hDle i)⟩
      · intro x hx y hy
        exact (hinc x hx y hy).trans (hscale i x y)
  refine ⟨ht, ?_, ?_⟩
  · intro n
    obtain ⟨hval, hdiff, hnext⟩ := hseries p K step (f n) (hcontrol n)
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact (hval x (interior_subset hx)).2
    · intro x hx y hy
      exact hdiff x (interior_subset hx) y (interior_subset hy)
    · intro hstep
      obtain ⟨hpoint, hinc⟩ := hnext hstep
      refine ⟨?_, hinc⟩
      intro x hx
      exact ⟨(hpoint x hx).1, (hpoint x hx).2.2⟩
  · filter_upwards [hsim] with a ha
    intro x hx hxa n
    subst a
    have hnorm (m i : ℕ) : ‖Y n i m x‖ ≤ (R i : ℝ) :=
      (hbound n i m x hx).trans (NNReal.coe_le_coe.mpr (hbudget i))
    exact (ha n (fun m => J n m x) (fun i => f n i x)
      hnorm (fun i => ht n i x hx)).2

end KnotHolonomy.ProofExecution20261113.OriginalTheSameObservedSharpBodyHasItsUniformInteriorDerivativeUnderOnePreassignedGeometricColumn
