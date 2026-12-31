import KnotHolonomy.ProofExecution20261113.OriginalCompletedCurvaturesExcludeConcentrationOnEveryCompactBody
import KnotHolonomy.ProofExecution20261113.OriginalSharpTraceHasItsUniformActualSelfDualBound
import KnotHolonomy.ProofExecution20261113.OriginalDominatingDivisorsControlBothActualUncutEnds
import KnotHolonomy.ProofExecution20261113.OriginalWorkingDiskEscapeHasOneCommonConeAndPhysicalCutThreshold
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
open KnotHolonomy.ProofExecution20261113.OriginalNestedPhysicalRegionsNeedOnlyOneSmallDropPeriod
open KnotHolonomy.ProofExecution20261113.OriginalEscapeNeedsNoExtraSectorOrChargeInput
open KnotHolonomy.ProofExecution20261113.OriginalCompatibleBirthCoversCanStayBelowOnePhysicalBubble
open Set KnotHolonomy
open KnotHolonomy.Dots.Interface
open KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers
open KnotHolonomy KnotHolonomy.Handoff20261011 KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Analysis.TwistedCircleGap

open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113.OriginalCompletedCurvaturesExcludeConcentrationOnEveryCompactBody
open KnotHolonomy.ProofExecution20261113.OriginalSharpTraceHasItsUniformActualSelfDualBound
open KnotHolonomy.ProofExecution20261113.OriginalDominatingDivisorsControlBothActualUncutEnds
open KnotHolonomy.ProofExecution20261113.OriginalWorkingDiskEscapeHasOneCommonConeAndPhysicalCutThreshold

namespace KnotHolonomy.ProofExecution20261113.OriginalWorkingDiskEscapeAvoidsConcentrationOnEveryActualCompactBody

universe u

theorem the_actual_working_disk_escape_has_uniform_physical_control_and_no_compact_body_concentration :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    ∃ a : ParameterInterval m, ∃ ha : a ∈ spectralParameters m,
      let x : SourceSpectralPoint := ⟨m, hm, a, ha⟩
      let freq : ℝ := a
      freq = 2 / (21 * (m : ℝ)) ∧ 0 < freq ∧
      8 * ((m : ℝ) / 87) * freq^2 < x.phaseAction ∧ x.phaseAction < 3 * freq / 4 ∧
      ∀ η : ℝ, 0 < η →
      ∃ ρ δ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < δ ∧
      ∀ θ : ℝ, 0 < θ →
      ∃ N : ℕ, 0 < N ∧
      ∀ d : ℕ, 4 ≤ d → d ≤ 100 →
      let ν := 21 * m * d
      0 < (ν : ℝ) ∧ (ν : ℝ) * freq = ((2 * d : ℕ) : ℝ) ∧
      max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
        (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (ν : ℝ) ∧
      ∀ disk : x.WorkingDisk,
      let p := SourceSpectralPoint.workingPositiveCount disk
      (p : ℝ) ≤ (m : ℝ) / 87 →
      ∀ S : ASDSetup.Raw.{u} disk.disk ν freq,
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference = 4 * (p : ℝ) * freq^2 →
    ∃ budget : ∀ e : Bool, IntrinsicGenerator (ASDGeometry.endKnot (K := disk.representative) e) → ℝ,
      (∀ e g, 0 ≤ budget e g) ∧
      (∀ (e : Bool), let K := ASDGeometry.endKnot (K := disk.representative) e
       ∀ (P : WeightedFamily K) (V : SmoothGradientOutput ν P),
        ∃ (Q : WeightedFamily K) (T : Perturbation →L[ℝ] Perturbation) (VQ : SmoothGradientOutput ν Q),
          Q.generator = P.generator ∧
          (∀ i, Q.weight i = max (P.weight i) (budget e (P.generator i))) ∧
          (∀ i, P.weight i ≤ Q.weight i ∧ budget e (Q.generator i) ≤ Q.weight i) ∧
          ‖T‖ ≤ 1 ∧
          (∀ p i, coefficient P (T p) i = coefficient Q p i) ∧
          (∀ p A, seriesValue P (T p) A = seriesValue Q p A) ∧
          (∀ p A, VQ.gradient p A = V.gradient (T p) A) ∧
          (∀ (i : ℕ) (A : SmoothConnection K), VQ.gradient (lp.single 1 i (Q.weight i)) A =
            V.gradient (lp.single 1 i (P.weight i)) A) ∧
          (∀ (p : Perturbation) (A : SmoothConnection K),
            ∀ᵐ y ∂patchedConeMeasure K (ν : ℝ), ‖formRows ν (VQ.gradient p A) y‖ ≤ 2 * ‖p‖)) ∧
    ∀ Z : ℕ → Atom S, ∃ R₀ : ℕ → ℝ≥0,
    ∀ (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0),
      (∀ i q, q ∈ tsupport (Z i).ζ → ¬ ActiveEnd S q) →
      ∃ (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S Z value further D Ω ∧
        ∀ (P : CobordismPerturbations.Data disk.representative) (V : ∀ e, SmoothGradientOutput ν (P.family e))
          (γ : ℝ) (ε C M L B : Bool → ℝ) (b : Coefficients),
        let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
        let X : Set S.Configuration := {x | ∃ (a : ℕ → ActualCore S) (z : ℕ → EquationSpace S)
          (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          actualFullZeroTrace S P.family V path γ ε C M L B Ω b x a z F W}
        let R := fun a c : ↥X => S.Equivalent a.val c.val
        let q : ↥X → Quot R := Quot.mk R
        0 ≤ γ → |γ| ≤ ρ → ‖b‖ ≤ ρ → |γ| ≤ 1/8 → (ν : ℝ) * ‖b‖^2 ≤ 1 → smallSelection γ path ε C M L B →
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
            (1 - γ^2) * (‖f n‖^2 / 2) ≤ 4 * Real.pi^2 * κ₀ + 2 * (1/2 : ℝ)^2 * ‖b‖^2 ∧
            (ν : ℝ) * (‖f n‖^2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2) ∧
            (let T := fun s : Set (NativeP S) => ∫ q in s, ‖f n q‖^2 / 2 ∂S.measure
            let Q := fun s : Set (NativeP S) => 4 * Real.pi^2 *
              (∫ q in s, ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric H q ∂S.measure)
            ∀ U : ℕ → Set (NativeP S), Antitone U →
            (∀ i, i < N → T (U i) - T (U (i+1)) ≤ θ →
              ∃ (s : Set (NativeP S)) (σ k l : ℤ),
                U (i+1) ⊆ s ∧ s ⊆ U i ∧ |σ| ≤ 1 ∧
                |Q s - 2 * Real.pi^2 * ((σ : ℝ) * x.phaseAction + 2 * (k : ℝ) + 4 * freq * (l : ℝ))| ≤ δ) →
            T (U N) < η)) ∧
          ((∃ j₀ : ℕ, ∀ i, R₀ i ≤ further i j₀) → P.CutoffConditions →
            (∀ e i, budget e ((P.family e).generator i) ≤ (P.family e).weight i) →
        (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (n : ℕ) (H : ASDClosedGraph.TwoForm S.bundle),
          sameNativeWeakCurvature S (y n).val H →
          ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
            (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H) q‖ ≤ C₀) ∧
        (∀ (a : Completion.Ambient disk.disk) (δ : ℝ), 0 < δ →
          ∃ O : Set (Completion.Ambient disk.disk), IsOpen O ∧ a ∈ O ∧
            ∀ n, (∫ q in (Subtype.val ⁻¹' O : Set (NativeP S)),
              ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ) ∧
        (∀ (K : Set (Completion.Ambient disk.disk)), IsCompact K → ∀ δ : ℝ, 0 < δ →
          ∃ 𝒰 : Finset (Set (Completion.Ambient disk.disk)), K ⊆ ⋃₀ (𝒰 : Set _) ∧
            ∀ O ∈ 𝒰, IsOpen O ∧
              ∀ n, (∫ q in (Subtype.val ⁻¹' O : Set (NativeP S)),
                ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ) ∧
        ∀ (a : Completion.Ambient disk.disk) (U : ℕ → Set (NativeP S)),
          (∀ O : Set (Completion.Ambient disk.disk), IsOpen O → a ∈ O →
            ∀ᶠ j in atTop, U j ⊆ Subtype.val ⁻¹' O) →
          ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ n,
            (∫ q in U j, ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ) ∧
          (∀ g : ℕ → ℕ, StrictMono g →
            ∀ z : ℕ → S.Configuration, (∀ n, S.Equivalent (y (g n)).val (z n)) →
            ¬ CauchySeq z) ∧
          ∀ K₀ : Set S.Configuration, IsCompact K₀ →
            ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ z : S.Configuration,
              S.Equivalent (y n).val z → ∀ x ∈ K₀, δ ≤ dist z x := by
  classical
  intro m hm
  obtain ⟨a, ha, hfreq, hpos, hlo, hhi, hperiod⟩ :=
    the_original_working_disk_escape_has_both_its_lifted_energy_ceiling_and_its_physical_cut_budget.{u}
      m hm
  refine ⟨a, ha, hfreq, hpos, hlo, hhi, ?_⟩
  intro η hη
  obtain ⟨ρ, δ, hρ, hρ1, hδ, hthreshold⟩ := hperiod η hη
  refine ⟨ρ, δ, hρ, hρ1, hδ, ?_⟩
  intro θ hθ
  obtain ⟨N, hN, hcovers⟩ := hthreshold θ hθ
  refine ⟨N, hN, ?_⟩
  intro d hdlo hdhi ν
  obtain ⟨hνreal, hcompat, hgap, hdisks⟩ := hcovers d hdlo hdhi
  refine ⟨hνreal, hcompat, hgap, ?_⟩
  have hν : 0 < ν := Nat.cast_pos.mp (show (0 : ℝ) < (ν : ℝ) from hνreal)
  intro disk p hp S
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let : MeasurableSpace (NativeP S) := borel _
  intro hG hMeasured hNormal hFlat hFrames href
  obtain ⟨budget, hbudget, htransfer, hends⟩ :=
    the_same_original_boundary_divisors_control_both_actual_uncut_ends_before_all_traces
      S hν hG
  refine ⟨budget, hbudget, htransfer, ?_⟩
  intro Z
  obtain ⟨R₀, hlocal⟩ :=
    the_same_sharp_body_trace_keeps_its_actual_self_dual_bound_for_all_weak_curvatures
      S hν hG hNormal hFlat hFrames Z
  refine ⟨R₀, ?_⟩
  intro value further hZ
  obtain ⟨D, Ω, htable, escape⟩ :=
    hdisks disk hp S hG hMeasured hNormal hFlat hFrames href Z value further hZ
  refine ⟨D, Ω, htable, ?_⟩
  intro P V γ ε C M L B b path X R q hg0 hg hb hg8 hb1 hsel base hreg r hsource hzero κ₀
  obtain ⟨y, f, energy, hseq, hcompact⟩ :=
    escape P V γ ε C M L B b hg0 hg hb hg8 hb1 hsel base hreg r hsource hzero
  refine ⟨y, f, energy, ?_, hseq, hcompact⟩
  intro hslot hcut hdom
  have hcap : (15/16 : ℝ) * (4 * Real.pi^2) < 4 * Real.pi^2 :=
    mul_lt_of_lt_one_left (by positivity) (by norm_num)
  obtain ⟨C₀, hC₀, hproj⟩ := hlocal value further D Ω htable hslot
  obtain ⟨E, hE, hgrad, _⟩ := hends P hcut hdom V
  let M' := C₀ * ‖b‖ + 2 * Real.pi^2 * E
  have hM' : 0 ≤ M' := add_nonneg (mul_nonneg hC₀ (norm_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hE)
  have hall (n : ℕ) (H : ASDClosedGraph.TwoForm S.bundle)
      (hH : sameNativeWeakCurvature S (y n).val H) :
      ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H) q‖ ≤ M' := by
    obtain ⟨a', z, F, W, htrace⟩ := (y n).property
    exact hproj P.family V path γ ε C M L B hsel E hE hgrad
      b (y n).val a' z F W htrace H hH
  refine ⟨⟨M', hM', hall⟩, ?_⟩
  choose H hdata using energy
  exact the_same_completed_subcritical_curvatures_exclude_actual_concentration_on_every_compact_body
    S hν hG (fun n => (y n).val) H f M' ((15/16 : ℝ) * (4 * Real.pi^2))
    hM' (by positivity) hcap (fun n => (hdata n).1) (fun n => (hdata n).2.1)
    (fun n => (hdata n).2.2.2.1) (fun n => hall n (H n) (hdata n).1)

end KnotHolonomy.ProofExecution20261113.OriginalWorkingDiskEscapeAvoidsConcentrationOnEveryActualCompactBody
