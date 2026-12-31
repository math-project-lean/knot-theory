import Lean
import KnotHolonomy.ProofExecution20261113.OriginalSameUncutPhysicalSlicesUnderTheActualCoreGauge
import KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceArrowsUseTheSameConjugatedGraph
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryCoulombSlicesSupplyTheirFullGaugeRealCharts
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle TopologicalSpace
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
open OriginalSameUncutPhysicalSlicesUnderTheActualCoreGauge
open OriginalFullZeroTraceArrowsUseTheSameConjugatedGraph
open OriginalOrdinaryCoulombSlicesSupplyTheirFullGaugeRealCharts
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 650000

namespace KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceIsSaturatedInItsOrdinaryGaugeCharts
universe u

def ExpectedSameActualFullZeroTraceSaturationB3038 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S →
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (B : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
    sharpBodyTable S Z value further B Ω →
    ∀ (P : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν (P e))
      (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B₀ : Bool → ℝ)
      (b : Coefficients),
    let X : Set S.Configuration := {x | ∃ (a : ℕ → ActualCore S) (y : ℕ → EquationSpace S)
      (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
      actualFullZeroTrace S P V path γ ε C M L B₀ Ω b x a y F W}
    (∀ a ∈ X, ∀ c, S.Equivalent a c → c ∈ X)

theorem the_same_actual_full_zero_trace_is_saturated_under_every_original_equivalence :
    ExpectedSameActualFullZeroTraceSaturationB3038.{u} := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hν hG hM Z value further B Ω hTable P V path γ ε C M L B₀ b X
  have h₂ : SameUncutInput.{u} := by
    intro K₁ disk₁ ν₁ omega₁ T
    letI := T.completion.ambientCharts
    letI := T.completion.ambientManifold
    letI : MeasurableSpace (NativeP T) := borel _
    intro hn ht u a a' hu R P₁ V₁ path₁ γ₁ ε₁ C₁ M₁ L₁ B₁ F F' W hw hs hF
    exact the_same_core_arrow_transports_both_original_uncut_slices_on_its_actual_timed_lift
      T hn ht u a a' hu R P₁ V₁ path₁ γ₁ ε₁ C₁ M₁ L₁ B₁ F F' W hw hs hF
  rintro x ⟨a,y,F,W,hz⟩ x' ⟨g,hg⟩
  obtain ⟨_,a',y',F',W',_,hz',_⟩ :=
    the_same_weak_arrow_preserves_the_original_full_zero_trace h₂
      S hν hG hM Z value further B Ω hTable P V path γ ε C M L B₀ b g x x' a y F W hg hz
  exact ⟨a',y',F',W',hz'⟩

def ExpectedActualFullZeroTraceOrdinaryChartsB3038 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S →
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (B : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
    sharpBodyTable S Z value further B Ω →
    ∀ (P : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν (P e))
      (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B₀ : Bool → ℝ)
      (b : Coefficients),
    let X : Set S.Configuration := {x | ∃ (a : ℕ → ActualCore S) (y : ℕ → EquationSpace S)
      (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
      actualFullZeroTrace S P V path γ ε C M L B₀ Ω b x a y F W}
    let R := fun a c : ↥X => S.Equivalent a.val c.val
    let q : ↥X → Quot R := Quot.mk R
    ∀ (base : ↥X),
    (∀ m : {m : Quot R // m ≠ q base},
      ∃ w : ↥X, q w = m.val ∧ OriginalRegularInput S X w) →
    T2Space (Quot R) ∧
    ∃ h : {m : Quot R // m ≠ q base} → OpenPartialHomeomorph (Quot R) ℝ,
      ∀ m : {m : Quot R // m ≠ q base},
        m.val ∈ (h m).source ∧ q base ∉ (h m).source

theorem the_saturated_original_full_zero_trace_has_its_actual_ordinary_charts :
    ExpectedActualFullZeroTraceOrdinaryChartsB3038.{u} := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hν hG hM Z value further B Ω hTable P V path γ ε C M L B₀ b X R q base hData
  have hsat : ∀ a ∈ X, ∀ c, S.Equivalent a c → c ∈ X :=
    the_same_actual_full_zero_trace_is_saturated_under_every_original_equivalence S hν hG hM
      Z value further B Ω hTable P V path γ ε C M L B₀ b
  exact the_same_ordinary_coulomb_slices_supply_every_actual_real_chart
    S hG hM X hsat base hData

#print axioms the_same_actual_full_zero_trace_is_saturated_under_every_original_equivalence
#print axioms the_saturated_original_full_zero_trace_has_its_actual_ordinary_charts

end KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceIsSaturatedInItsOrdinaryGaugeCharts
