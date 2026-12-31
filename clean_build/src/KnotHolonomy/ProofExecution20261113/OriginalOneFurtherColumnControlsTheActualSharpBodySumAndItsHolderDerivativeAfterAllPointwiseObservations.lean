import KnotHolonomy.ProofExecution20261113.OriginalTheSameDividedColumnSeriesPreservesBothHolderStepsAndTheActualPointwiseLimit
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
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (coreConnection)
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
open private realize_partial_sums from KnotHolonomy.ProofExecution20261113.OriginalAUniformlyBoundedMovingObservationPreservesTheDividedSeriesAtAlmostEveryPoint
set_option maxRecDepth 56000
set_option maxHeartbeats 157000000
set_option synthInstance.maxHeartbeats 1650000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFurtherColumnControlsTheActualSharpBodySumAndItsHolderDerivativeAfterAllPointwiseObservations

universe u

theorem the_actual_sharp_body_table_has_the_same_observed_limit_and_derivative_with_the_original_fixed_divisor :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (B : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further B Ω →
      ∀ (R : ℕ → ℝ≥0), (∃ j₀ : ℕ, ∀ i, R i ≤ further i j₀) →
      ∀ b : Coefficients,
      let D := fun i => (R i : ℝ)
      let c := fixedDivisor value (withActualGeometricValue B further)
      let a := fun i => b i / c i
      ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
      ∃ C : ℝ, 0 < C ∧
      (∀ (p : ℝ) (K : Set E) (nextStep : Prop),
      let input := fun (i : ℕ) (g : E → F) =>
        (∀ x ∈ K, ‖g x‖ ≤ D i) ∧
        (∀ x ∈ K, ∀ y ∈ K, ‖g x - g y‖ ≤ D i * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ K, HasFDerivAt g (fderiv ℝ g x) x ∧ ‖fderiv ℝ g x‖ ≤ D i) ∧
          ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ D i * dist x y ^ p)
      ∀ f : ℕ → E → F, (∀ i, input i (f i)) →
        let Y := fun x => ∑' i, a i • f i x
        (∀ x ∈ K, HasSum (fun i => a i • f i x) (Y x) ∧ ‖Y x‖ ≤ C) ∧
        (∀ x ∈ K, ∀ y ∈ K, ‖Y x - Y y‖ ≤ C * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ interior K, HasFDerivAt Y (fderiv ℝ Y x) x ∧
            HasSum (fun i => a i • fderiv ℝ (f i) x) (fderiv ℝ Y x) ∧
            ‖fderiv ℝ Y x‖ ≤ C) ∧
          ∀ x ∈ interior K, ∀ y ∈ interior K,
            ‖fderiv ℝ Y x - fderiv ℝ Y y‖ ≤ C * dist x y ^ p)) ∧
      ∀ w : ℕ → ActualCore S,
        ∃ (A : ℕ → ASDConfiguration.SmoothSU2Connection S.bundle)
          (T : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle),
        (∀ n, (A n).val.val = coreConnection S (w n)) ∧
        (∀ n i, fixedPhysicalAtomRead S (Z i) (A n) (T n i)) ∧
        (∀ n i q, q ∉ tsupport (Z i).ζ → T n i q = 0) ∧
        ∀ᵐ q ∂S.measure,
          ∀ (J : ℕ → ActualReadVector →L[ℝ] F) (g : ℕ → F),
            (∀ n i, ‖J n (readOriginalFullCurvature S (T n i) q)‖ ≤ D i) →
            (∀ i, Tendsto (fun n => J n (readOriginalFullCurvature S (T n i) q))
              atTop (𝓝 (g i))) →
            HasSum (fun i => a i • g i) (∑' i, a i • g i) ∧
            Tendsto (fun n => J n (Ω (w n) b q)) atTop (𝓝 (∑' i, a i • g i)) := by
  intro Knot disk ν omega S
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let : MeasurableSpace (NativeP S) := borel _
  intro Z value further B Ω htable R hslot b D c a E F _ _ _ _ _
  obtain ⟨j₀, hj⟩ := hslot
  let tame := withActualGeometricValue B further
  have hrow (i : ℕ) : D i ≤ (tame i (j₀ + 1) : ℝ) := by
    change (R i : ℝ) ≤ (further i j₀ : ℝ)
    exact NNReal.coe_le_coe.mpr (hj i)
  have hD (i : ℕ) : 0 ≤ D i := (R i).coe_nonneg
  obtain ⟨L, hL, hc, hbudget⟩ :=
    same_fixed_body_divisor_has_its_physical_value_budget D value tame (j₀ + 1) hD hrow
  obtain ⟨C, hC, hseries⟩ :=
    a_single_divisor_budget_suffices_for_the_real_series_its_derivative_and_the_core_limit
      (E := E) (F := F) c D b L hL hc (fun i => ⟨hD i, hbudget i⟩)
  refine ⟨C, hC, ?_, ?_⟩
  · intro p K nextStep input f hf
    obtain ⟨hval, hdiff, hnext, _⟩ := hseries p K nextStep f hf
    exact ⟨hval, hdiff, hnext⟩
  intro w
  have hstage (n : ℕ) :
      ∃ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (T : ℕ → ASDClosedGraph.TwoForm S.bundle) (H : ℕ → PhysicalBodyRead S),
        A.val.val = coreConnection S (w n) ∧
        (∀ i, fixedPhysicalAtomRead S (Z i) A (T i)) ∧
        (∀ i q, q ∉ tsupport (Z i).ζ → T i q = 0) ∧
        (∀ i, ∀ᵐ q ∂S.measure, H i q = readOriginalFullCurvature S (T i) q) ∧
        HasSum (fun i => a i • H i) (Ω (w n) b) := by
    obtain ⟨A, T, H, hA, hT, _hsd, hsupp, heq, hsum, _rest⟩ :=
      htable.2.2 (w n)
    exact ⟨A, T, H, hA, hT, hsupp, heq, hsum b⟩
  choose A T H hA hT hsupp heq hsum using hstage
  refine ⟨A, T, hA, hT, hsupp, ?_⟩
  have hsim : ∀ᵐ q ∂S.measure, ∀ n i,
      H n i q = readOriginalFullCurvature S (T n i) q :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr (heq n)
  have hpart : ∀ᵐ q ∂S.measure, ∀ n, ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun k => ∑ i ∈ Finset.range (s k), a i • H n i q)
        atTop (𝓝 (Ω (w n) b q)) :=
    ae_all_iff.mpr fun n => realize_partial_sums a (H n) (Ω (w n) b) (hsum n)
  filter_upwards [hsim, hpart] with q hq hreal
  intro J g hbound hlim
  let V := fun n i => J n (readOriginalFullCurvature S (T n i) q)
  have hg (i : ℕ) : ‖g i‖ ≤ D i :=
    le_of_tendsto (hlim i).norm (Eventually.of_forall fun n => hbound n i)
  let f := fun i (_ : E) => g i
  have hx : (0 : E) ∈ ({0} : Set E) := Set.mem_singleton _
  have hconst := hseries 0 ({0} : Set E) False f (by
    intro i
    refine ⟨fun _ _ => hg i, ?_, fun h => False.elim h⟩
    intro x _ y _
    simpa only [f, sub_self, norm_zero, Real.rpow_zero, mul_one] using hD i)
  have hsumg : HasSum (fun i => a i • g i) (∑' i, a i • g i) :=
    (hconst.1 0 hx).1
  obtain ⟨hsV, htV⟩ := hconst.2.2.2 0 hx V hbound hlim
  refine ⟨hsumg, ?_⟩
  have hident (n : ℕ) : J n (Ω (w n) b q) = ∑' i, a i • V n i := by
    obtain ⟨s, hmono, hsub⟩ := hreal n
    have hobs : Tendsto (fun k => J n (∑ i ∈ Finset.range (s k), a i • H n i q))
        atTop (𝓝 (J n (Ω (w n) b q))) :=
      ((J n).continuous.tendsto _).comp hsub
    have hprefix :
        (fun k => J n (∑ i ∈ Finset.range (s k), a i • H n i q)) =
          (fun k => ∑ i ∈ Finset.range (s k), a i • V n i) := by
      funext k
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hq n i]
      exact map_smul (J n) (a i) (readOriginalFullCurvature S (T n i) q)
    rw [hprefix] at hobs
    exact tendsto_nhds_unique hobs
      ((hsV n).hasSum.tendsto_sum_nat.comp hmono.tendsto_atTop)
  rw [show (fun n => J n (Ω (w n) b q)) = (fun n => ∑' i, a i • V n i) from funext hident]
  exact htV

end KnotHolonomy.ProofExecution20261113.OriginalOneFurtherColumnControlsTheActualSharpBodySumAndItsHolderDerivativeAfterAllPointwiseObservations
