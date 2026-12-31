import Mathlib.Topology.Sequences
import KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceIsSaturatedInItsOrdinaryGaugeCharts
import KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceGivesItsActualEscapingSequenceAndEnergyRows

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
open KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceGivesItsActualEscapingSequenceAndEnergyRows

namespace KnotHolonomy.ProofExecution20261113.OriginalEscapingZeroTraceHasNoConvergentGaugeSubsequence

universe u

theorem the_original_escaping_zero_trace_admits_no_convergent_regauged_subsequence :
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
        IsClosed X ∧
        ∃ (y : ℕ → ↥X) (f : ℕ → PhysicalBodyRead S),
          (∀ g : ℕ → ℕ, StrictMono g →
            ∀ z : ℕ → S.Configuration, (∀ n, S.Equivalent (y (g n)).val (z n)) →
            ∀ x : S.Configuration, ¬ Tendsto z atTop (𝓝 x)) ∧
          ∀ n, ∃ (H : ASDClosedGraph.TwoForm S.bundle) (κ : ℝ)
            (p z₁ d : PhysicalBodyRead S),
            sameNativeWeakCurvature S (y n).val H ∧ nativeKappa S (y n).val κ ∧
            (∀ κ', nativeKappa S (y n).val κ' → κ' = κ) ∧
            ((fun q => f n q) =ᵐ[S.measure] readOriginalFullCurvature S H) ∧
            ((fun q => p q) =ᵐ[S.measure] readOriginalFullCurvature S
              (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H)) ∧
            p + z₁ + d = 0 ∧
            ‖p‖^2 / 2 = ‖z₁‖^2 / 2 + ‖d‖^2 / 2 ∧
            2 * (‖z₁‖^2 / 2) ≤ γ^2 * (‖f n‖^2 / 2) ∧
            ‖d‖^2 / 2 ≤ (1/2 : ℝ)^2 * ‖b‖^2 ∧
            ‖f n‖^2 / 2 = 4 * Real.pi^2 * κ + 2 * (‖p‖^2 / 2) ∧
            (1 - γ^2) * (‖f n‖^2 / 2) ≤ 4 * Real.pi^2 * κ + 2 * (1/2 : ℝ)^2 * ‖b‖^2 := by
  classical
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hν hGeom hM hN hFlat hFrames Z value further hInt
  obtain ⟨D, Ω, hTable, hEsc⟩ :=
    the_original_combined_perturbation_forces_its_actual_escaping_sequence_with_energy_rows
      S hν hGeom hM hN hFlat hFrames Z value further hInt
  refine ⟨D, Ω, hTable, ?_⟩
  intro P V γ ε C M L B b path X R q h0 h1 hsmall base hData r hz hr
  obtain ⟨y, _, hBad, hRows⟩ := hEsc P V γ ε C M L B b h0 h1 hsmall base hData r hz hr
  have hSat : ∀ a ∈ X, ∀ c, S.Equivalent a c → c ∈ X :=
    the_same_actual_full_zero_trace_is_saturated_under_every_original_equivalence
      S hν hGeom hM Z value further D Ω hTable P.family V path γ ε C M L B b
  have hClosed : IsClosed X := by
    obtain ⟨_, _, _, _, hb⟩ := base.property
    obtain ⟨z₀, hz₀, _⟩ := hb.1
    let U : Set (S.Configuration × EquationSpace S) :=
      {p | ∃ (a : ActualCore S) (v : EquationSpace S) (F W : ASDClosedGraph.TwoForm S.bundle),
        p = (actualCoreOf S a, v) ∧ fullCoreRows S P.family V path γ ε C M L B Ω b a v F W}
    have heq : X = (fun x : S.Configuration => (x, z₀)) ⁻¹' closure U := by
      ext x
      change x ∈ X ↔ (x, z₀) ∈ closure U
      rw [mem_closure_iff_seq_limit]
      constructor
      · rintro ⟨a, v, F, W, ht⟩
        obtain ⟨w, hw, hlim⟩ := ht.1
        have hwz : w = z₀ := Subtype.ext (hw.trans hz₀.symm)
        subst w
        exact ⟨fun n => (actualCoreOf S (a n), v n),
          fun n => ⟨a n, v n, F n, W n, rfl, ht.2 n⟩, hlim⟩
      · rintro ⟨u, hu, hlim⟩
        change ∀ n, ∃ (a : ActualCore S) (v : EquationSpace S)
          (F W : ASDClosedGraph.TwoForm S.bundle),
          u n = (actualCoreOf S a, v) ∧ fullCoreRows S P.family V path γ ε C M L B Ω b a v F W at hu
        choose a v F W hpair hrow using hu
        refine ⟨a, v, F, W, ⟨z₀, hz₀, ?_⟩, hrow⟩
        exact hlim.congr' (Eventually.of_forall hpair)
    rw [heq]
    exact isClosed_closure.preimage (continuous_id.prodMk continuous_const)
  choose a v F W _htrace H κ f hEnergy using hRows
  refine ⟨hClosed, y, f, ?_, ?_⟩
  · intro g hg z he x hx
    have hmem : ∀ n, z n ∈ X :=
      fun n => hSat _ (y (g n)).property _ (he n)
    have hxm : x ∈ X := hClosed.mem_of_tendsto hx (Eventually.of_forall hmem)
    let w : ℕ → ↥X := fun n => ⟨z n, hmem n⟩
    have hw : Tendsto w atTop (𝓝 (⟨x, hxm⟩ : ↥X)) := tendsto_subtype_rng.mpr hx
    have hq : Continuous q := continuous_quot_mk (r := R)
    have heq : (q ∘ y) ∘ g = q ∘ w := by
      funext n
      exact Quot.sound (show R (y (g n)) (w n) from he n)
    apply hBad g hg (q ⟨x, hxm⟩)
    rw [heq]
    exact (hq.tendsto _).comp hw
  · intro n
    obtain ⟨p, z₁, d, _, _, hH, hκ, huniq, hf, hp, _, _, _, _, _, hsum, _,
      hsplit, hbound, hd, hid, hineq, _⟩ := hEnergy n
    exact ⟨H n, κ n, p, z₁, d, hH, hκ, huniq, hf, hp, hsum, hsplit, hbound, hd, hid, hineq⟩

end KnotHolonomy.ProofExecution20261113.OriginalEscapingZeroTraceHasNoConvergentGaugeSubsequence
