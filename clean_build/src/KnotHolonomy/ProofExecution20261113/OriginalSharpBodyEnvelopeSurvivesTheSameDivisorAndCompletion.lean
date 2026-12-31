import KnotHolonomy.ProofExecution20261113.OriginalDividedAtomSeriesRetainsItsUniformPhysicalBoundInTheLimit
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
open KnotHolonomy.ProofExecution20261113.OriginalDividedAtomSeriesRetainsItsUniformPhysicalBoundInTheLimit

namespace KnotHolonomy.ProofExecution20261113.OriginalSharpBodyEnvelopeSurvivesTheSameDivisorAndCompletion

universe u

theorem the_same_sharp_body_table_retains_its_uniform_actual_pointwise_budget_after_completion :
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
        ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℕ → ActualCore S) (b : Coefficients) (d : PhysicalBodyRead S),
          Tendsto (fun n => Ω (a n) b) atTop (𝓝 d) →
          (∀ n, ∀ᵐ q ∂S.measure, ‖Ω (a n) b q‖ ≤ C * ‖b‖) ∧
          (∀ᵐ q ∂S.measure, ‖d q‖ ≤ C * ‖b‖) := by
  classical
  intro Knot disk ν omega S
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let : MeasurableSpace (NativeP S) := borel _
  intro Z value further D Ω htable R hbound hslot
  obtain ⟨j₀, hj⟩ := hslot
  let tame := withActualGeometricValue D further
  let c := fixedDivisor value tame
  have hrow (i : ℕ) : (R i : ℝ) ≤ (tame i (j₀ + 1) : ℝ) := by
    change (R i : ℝ) ≤ (further i j₀ : ℝ)
    exact NNReal.coe_le_coe.mpr (hj i)
  obtain ⟨C, hC, hc, hbudget⟩ :=
    same_fixed_body_divisor_has_its_physical_value_budget (fun i => (R i : ℝ))
      value tame (j₀ + 1) (fun i => (R i).coe_nonneg) hrow
  refine ⟨C, hC, ?_⟩
  intro a b d hlim
  have hstage (n : ℕ) : ∃ H : ℕ → PhysicalBodyRead S,
      (∀ i, ∀ᵐ q ∂S.measure, ‖H i q‖ ≤ C * c i) ∧
      HasSum (fun i => (b i / c i) • H i) (Ω (a n) b) := by
    obtain ⟨A, T, H, _hA, hT, _hsd, _hsupp, heq, hsum, _rest⟩ := htable.2.2 (a n)
    refine ⟨H, ?_, hsum b⟩
    intro i
    filter_upwards [heq i] with q hq
    change H i q = readOriginalFullCurvature S (T i) q at hq
    rw [hq]
    exact (hbound i A (T i) (hT i) q).trans ((div_le_iff₀ (hc i)).mp (hbudget i))
  choose H hH hsum using hstage
  exact the_original_divided_series_and_its_actual_ltwo_limit_retain_the_same_pointwise_budget
    S.measure c b H (fun n => Ω (a n) b) d C hC hc hH hsum hlim

end KnotHolonomy.ProofExecution20261113.OriginalSharpBodyEnvelopeSurvivesTheSameDivisorAndCompletion
