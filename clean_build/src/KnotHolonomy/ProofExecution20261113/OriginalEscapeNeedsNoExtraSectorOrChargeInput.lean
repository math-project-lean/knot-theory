import KnotHolonomy.ProofExecution20261113.OriginalOneChargeServesAllContinuousPhysicalEnergyReads
import KnotHolonomy.ProofExecution20261113.OriginalZeroConfigurationReadsTheActualSmoothReferenceCharge
import KnotHolonomy.ProofExecution20261113.OriginalEscapeAvoidsEveryCompactSetInEveryGauge
import KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceIsSaturatedInItsOrdinaryGaugeCharts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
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
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 650000
open KnotHolonomy.ProofExecution20261113.OriginalOneChargeServesAllContinuousPhysicalEnergyReads
open KnotHolonomy.ProofExecution20261113.OriginalZeroConfigurationReadsTheActualSmoothReferenceCharge
open KnotHolonomy.ProofExecution20261113.OriginalEscapeAvoidsEveryCompactSetInEveryGauge

namespace KnotHolonomy.ProofExecution20261113.OriginalEscapeNeedsNoExtraSectorOrChargeInput

universe u

theorem the_actual_escape_uses_the_original_reference_integral_without_a_sector_input :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let κ := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference
    ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference ∧
    (∀ x : S.Configuration, ∀ v : ℝ, nativeKappa S x v ↔ v = κ) ∧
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
        let κ₀ := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference
        ∃ (y : ℕ → ↥X) (f : ℕ → PhysicalBodyRead S),
          (∀ n, ∃ H : ASDClosedGraph.TwoForm S.bundle,
            sameNativeWeakCurvature S (y n).val H ∧
            ((fun q => f n q) =ᵐ[S.measure] readOriginalFullCurvature S H) ∧
            (1 - γ^2) * (‖f n‖^2 / 2) ≤ 4 * Real.pi^2 * κ₀ + 2 * (1/2 : ℝ)^2 * ‖b‖^2) ∧
          (∀ g : ℕ → ℕ, StrictMono g →
            ∀ z : ℕ → S.Configuration, (∀ n, S.Equivalent (y (g n)).val (z n)) →
            ¬ CauchySeq z) ∧
          ∀ K₀ : Set S.Configuration, IsCompact K₀ →
            ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ z : S.Configuration,
              S.Equivalent (y n).val z → ∀ x ∈ K₀, δ ≤ dist z x := by
  classical
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hν hGeom hM hN hFlat hFrames κ
  obtain ⟨hint, x₀, _, _, hzero⟩ :=
    the_original_zero_configuration_reads_the_actual_smooth_reference_charge
      S hν hGeom hN hFlat hFrames
  obtain ⟨raw, proj, _, _, _, _, c, hc⟩ :=
    the_same_actual_charge_serves_every_continuous_physical_energy_read
      S hν hGeom hM hN hFlat hFrames
  have hκ : κ = c := (hc x₀).2.1 κ hzero
  have hAll (x : S.Configuration) (v : ℝ) : nativeKappa S x v ↔ v = κ := by
    constructor
    · intro hv
      exact ((hc x).2.1 v hv).trans hκ.symm
    · intro hv
      rw [hv.trans hκ]
      exact (hc x).1
  refine ⟨hint, hAll, ?_⟩
  intro Z value further hInt
  obtain ⟨D, Ω, hTable, hEsc⟩ :=
    the_same_escaping_curvatures_avoid_every_compact_set_uniformly_in_gauge
      S hν hGeom hM hN hFlat hFrames Z value further hInt
  refine ⟨D, Ω, hTable, ?_⟩
  intro P V γ ε C M L B b path X R q h0 h1 hsmall base hData r hz hr
  exact hEsc P V γ ε C M L B b h0 h1 hsmall base hData r hz hr κ
    (fun x _ => (hAll x κ).2 rfl)

end KnotHolonomy.ProofExecution20261113.OriginalEscapeNeedsNoExtraSectorOrChargeInput
