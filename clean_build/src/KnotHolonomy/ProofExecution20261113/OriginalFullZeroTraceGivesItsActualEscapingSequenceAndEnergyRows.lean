import Lean
import KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceIsSaturatedInItsOrdinaryGaugeCharts
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryCoulombSlicesSupplyTheirFullGaugeRealCharts
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalReducerForcesItsActualEscapingSequence
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeJets
import Mathlib.MeasureTheory.Measure.SeparableMeasure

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
open KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceIsSaturatedInItsOrdinaryGaugeCharts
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

namespace KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceGivesItsActualEscapingSequenceAndEnergyRows
universe u

private theorem original_config_sc {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega)
    (hGeom : S.GeometryConditions) : SecondCountableTopology S.Configuration := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientSecondCountable
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : IsLocallyFiniteMeasure S.measure :=
    actual_native_metric_volume_is_locally_finite
      S.completion S.metricData.metric S.measure hGeom.volume
  letI : SigmaFinite S.measure := inferInstance
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  letI : MeasureTheory.IsSeparable S.measure := inferInstance
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  letI : SecondCountableTopology
      (ASDDomains.JetSpace (G := S.completion) S.measure 1 (S.order - 1)) := inferInstance
  infer_instance

def ExpectedActualEnergyOnTheEscapingSequenceB3038 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0),
      (∀ i q, q ∈ tsupport (Z i).ζ → ¬ ActiveEnd S q) →
      ∃ (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S Z value further D Ω ∧
        ∀ (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e))
          (γ : ℝ) (ε C M L B : Bool → ℝ) (b : Coefficients),
        let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
        let X : Set S.Configuration := {x | ∃ (a : ℕ → ActualCore S) (z : ℕ → EquationSpace S)
          (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          actualFullZeroTrace S P.family V path γ ε C M L B Ω b x a z F W}
        let R := fun a c : ↥X => S.Equivalent a.val c.val
        let q : ↥X → Quot R := Quot.mk R
        0 ≤ γ → γ < 1 → smallSelection γ path ε C M L B →
        ∀ (base : ↥X),
        (∀ m : {m : Quot R // m ≠ q base},
          ∃ w : ↥X, q w = m.val ∧ OriginalRegularInput S X w) →
        ∀ r : OpenPartialHomeomorph (Quot R) NNReal,
        q base ∈ r.source → r (q base) = 0 →
        ∃ y : ℕ → ↥X,
          (∀ m : Quot R, ∃ U : Set (Quot R), IsOpen U ∧ m ∈ U ∧
            ∀ᶠ n in atTop, q (y n) ∉ U) ∧
          (∀ f : ℕ → ℕ, StrictMono f → ∀ m : Quot R,
            ¬ Tendsto ((q ∘ y) ∘ f) atTop (nhds m)) ∧
          ∀ n, ∃ (a : ℕ → ActualCore S) (z : ℕ → EquationSpace S)
            (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
            actualFullZeroTrace S P.family V path γ ε C M L B Ω b (y n).val a z F W ∧
            ∃ (H : ASDClosedGraph.TwoForm S.bundle) (κ : ℝ)
              (f p z₁ d : PhysicalBodyRead S) (fn zn : ℕ → PhysicalBodyRead S),
              sameNativeWeakCurvature S (y n).val H ∧ nativeKappa S (y n).val κ ∧
              (∀ κ', nativeKappa S (y n).val κ' → κ' = κ) ∧
              ((fun q => f q) =ᵐ[S.measure] readOriginalFullCurvature S H) ∧
              ((fun q => p q) =ᵐ[S.measure] readOriginalFullCurvature S
                (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H)) ∧
              (∀ j, (fun q => fn j q) =ᵐ[S.measure] readOriginalFullCurvature S (F j)) ∧
              (∀ j, (fun q => zn j q) =ᵐ[S.measure] readOriginalFullCurvature S
                (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (W j))) ∧
              Tendsto fn atTop (𝓝 f) ∧ Tendsto zn atTop (𝓝 z₁) ∧
              Tendsto (fun j => Ω (a j) b) atTop (𝓝 d) ∧
              p + z₁ + d = 0 ∧
              (∀ j, ‖zn j‖^2 ≤ γ^2 * (‖fn j‖^2 / 2)) ∧
              ‖p‖^2 / 2 = ‖z₁‖^2 / 2 + ‖d‖^2 / 2 ∧
              2 * (‖z₁‖^2 / 2) ≤ γ^2 * (‖f‖^2 / 2) ∧
              ‖d‖^2 / 2 ≤ (1/2 : ℝ)^2 * ‖b‖^2 ∧
              ‖f‖^2 / 2 = 4 * Real.pi^2 * κ + 2 * (‖p‖^2 / 2) ∧
              (1 - γ^2) * (‖f‖^2 / 2) ≤ 4 * Real.pi^2 * κ + 2 * (1/2 : ℝ)^2 * ‖b‖^2 ∧
              -((1/2 : ℝ)^2 * ‖b‖^2 / (2 * Real.pi^2)) ≤ κ ∧
              ‖f‖^2 / 2 ≤ (4 * Real.pi^2 * κ + 2 * (1/2 : ℝ)^2 * ‖b‖^2) / (1 - γ^2)

theorem the_original_combined_perturbation_forces_its_actual_escaping_sequence_with_energy_rows :
    ExpectedActualEnergyOnTheEscapingSequenceB3038.{u} := by
  classical
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hν hGeom hM hN hFlat hFrames Z value further hInt
  obtain ⟨D,Ω,hTable,hEnergy⟩ :=
    the_original_forced_body_has_its_actual_global_energy_control
      S hν hGeom hN hFlat hFrames Z value further hInt
  refine ⟨D,Ω,hTable,?_⟩
  intro P V γ ε C M L B b path X R q h0 h1 hsmall base hData r hz hr
  obtain ⟨hHaus,h,hh⟩ :=
    the_saturated_original_full_zero_trace_has_its_actual_ordinary_charts
      S hν hGeom hM Z value further D Ω hTable P.family V path γ ε C M L B b base hData
  letI : SecondCountableTopology S.Configuration := original_config_sc S hGeom
  letI : SecondCountableTopology ↥X := inferInstance
  have hs : Function.Surjective q := fun z => Quot.exists_rep z
  obtain ⟨y,hEsc,hBad,_⟩ :=
    @KnotHolonomy.ProofExecution20261113.OriginalReducerForcesItsActualEscapingSequence.the_same_original_reducer_forces_its_actual_sequence_without_unbroken_subsequences.{_,_,0,0,0}
      ↥X inferInstance inferInstance (Quot R) inferInstance hHaus q (q base) r h
      (continuous_quot_mk (r := R)) hs hz hr hh
  refine ⟨y,hEsc,hBad,?_⟩
  intro n
  obtain ⟨a,z,F,W,hw⟩ := (y n).property
  refine ⟨a,z,F,W,hw,?_⟩
  exact hEnergy P.family V path γ ε C M L B b (y n).val a z F W h0 h1 hsmall hw

open Lean Lean.Elab Command in
run_cmd do
  let main := ``the_original_combined_perturbation_forces_its_actual_escaping_sequence_with_energy_rows
  let en ← getEnv
  let roles := #[("actual-original-saturation-charts", ``KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceIsSaturatedInItsOrdinaryGaugeCharts.the_saturated_original_full_zero_trace_has_its_actual_ordinary_charts, 26),
    ("same-body-table-energy", ``KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl.the_original_forced_body_has_its_actual_global_energy_control, 14),
    ("actual-escaping-sequence", ``KnotHolonomy.ProofExecution20261113.OriginalReducerForcesItsActualEscapingSequence.the_same_original_reducer_forces_its_actual_sequence_without_unbroken_subsequences, 15)]
  for (key,h,n) in roles do
    let some (.thmInfo actual) := en.find? main
      | throwError m!"B3038 cold original caller absent: {main}"
    let some term := actual.value.find? (fun e => e.getAppFn.isConstOf h && e.getAppNumArgs' == n)
      | throwError m!"B3038 cold: original {key} not applied with {n} arguments"
    logInfo m!"B3038_COLD_ACTUAL {key} root={main} callee={h} argc={term.getAppNumArgs'}"

#print axioms the_original_combined_perturbation_forces_its_actual_escaping_sequence_with_energy_rows

end KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceGivesItsActualEscapingSequenceAndEnergyRows
