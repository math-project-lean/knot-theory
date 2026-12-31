import KnotHolonomy.ProofExecution20261113.OriginalNestedPhysicalRegionsNeedOnlyOneSmallDropPeriod
import KnotHolonomy.ProofExecution20261113.OriginalEscapeNeedsNoExtraSectorOrChargeInput
import KnotHolonomy.ProofExecution20261113.OriginalCompatibleBirthCoversCanStayBelowOnePhysicalBubble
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

namespace KnotHolonomy.ProofExecution20261113.OriginalWorkingDiskEscapeHasOneCommonConeAndPhysicalCutThreshold

universe u

theorem the_original_working_disk_escape_has_both_its_lifted_energy_ceiling_and_its_physical_cut_budget :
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
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0),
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
          (∀ g : ℕ → ℕ, StrictMono g →
            ∀ z : ℕ → S.Configuration, (∀ n, S.Equivalent (y (g n)).val (z n)) →
            ¬ CauchySeq z) ∧
          ∀ K₀ : Set S.Configuration, IsCompact K₀ →
            ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ z : S.Configuration,
              S.Equivalent (y n).val z → ∀ x ∈ K₀, δ ≤ dist z x := by
  intro m hm
  obtain ⟨a, ha, hw, hwpos, hl, hu, control⟩ :=
    the_original_physical_energy_is_small_beyond_the_common_finite_cut_depth.{u} m hm
  let freq : ℝ := a
  refine ⟨a, ha, hw, hwpos, hl, hu, ?_⟩
  intro η hη
  obtain ⟨ρ, δ, hr, hr1, hd, bound⟩ := control η hη
  refine ⟨ρ, δ, hr, hr1, hd, ?_⟩
  intro θ hθ
  obtain ⟨N, hN, tails⟩ := bound θ hθ
  refine ⟨N, hN, ?_⟩
  intro d hdlo hdhi ν
  obtain ⟨hpos, hcompat, _, _, _, _, hmax, _, lifted⟩ :=
    a_range_of_actual_compatible_birth_covers_stays_below_one_physical_bubble
      m freq hm hw d hdlo hdhi
  refine ⟨hpos, hcompat, hmax, ?_⟩
  have hν : 0 < ν := Nat.cast_pos.mp (show (0 : ℝ) < (ν : ℝ) from hpos)
  intro disk p hp S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hGeom hMeasured hNormal hFlat hFrames href Z value further hZ
  obtain ⟨_, hcharge, produce⟩ :=
    the_actual_escape_uses_the_original_reference_integral_without_a_sector_input
      S hν hGeom hMeasured hNormal hFlat hFrames
  obtain ⟨D, Ω, htable, escape⟩ := produce Z value further hZ
  refine ⟨D, Ω, htable, ?_⟩
  intro P V γ ε C M L B b path X R q hg0 hg hb hg8 hb1 hsel base hreg r hsource hzero κ₀
  have hg1 : γ < 1 := lt_of_le_of_lt ((le_abs_self γ).trans hg) hr1
  obtain ⟨y, f, energy, hseq, hcompact⟩ :=
    escape P V γ ε C M L B b hg0 hg1 hsel base hreg r hsource hzero
  refine ⟨y, f, ?_, hseq, hcompact⟩
  intro n
  obtain ⟨H, hH, hf, hY⟩ := energy n
  have hbound : (1 - γ^2) * (‖f n‖^2 / 2) ≤
      4 * Real.pi^2 * (4 * (p : ℝ) * freq^2) + 2 * (1/2 : ℝ)^2 * ‖b‖^2 := by
    rw [← href]
    exact hY
  have hv : nativeKappa S (y n).val (4 * (p : ℝ) * freq^2) :=
    (hcharge (y n).val _).2 href.symm
  have hbabs : |‖b‖| ≤ ρ := by rwa [abs_of_nonneg (norm_nonneg b)]
  refine ⟨H, hH, hf, hY, (lifted p γ ‖b‖ (‖f n‖^2 / 2) hp hg8 hb1 hbound).2.1, ?_⟩
  exact tails S hν hGeom hNormal hFlat hFrames p γ ‖b‖ (y n).val H (f n)
    hp hg hbabs hH hf hv hbound

end KnotHolonomy.ProofExecution20261113.OriginalWorkingDiskEscapeHasOneCommonConeAndPhysicalCutThreshold
