import KnotHolonomy.ProofExecution20261113.OriginalSmallDropCutsControlAllNestedPhysicalEnergyTails
import KnotHolonomy.ProofExecution20261113.OriginalEveryLocalChargeDefectIsControlledByTheGlobalEnergy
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
open KnotHolonomy.ProofExecution20261113.OriginalSmallDropCutsControlAllNestedPhysicalEnergyTails
open KnotHolonomy.ProofExecution20261113.OriginalEveryLocalChargeDefectIsControlledByTheGlobalEnergy
open Set KnotHolonomy
open KnotHolonomy.Dots.Interface
open KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers

namespace KnotHolonomy.ProofExecution20261113.OriginalNestedPhysicalRegionsNeedOnlyOneSmallDropPeriod

universe u

theorem the_original_physical_energy_is_small_beyond_the_common_finite_cut_depth :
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
      ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ}
    (S : ASDSetup.Raw.{u} disk ν freq),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (P : ℕ) (γ b : ℝ) (y : S.Configuration) (F : ASDClosedGraph.TwoForm S.bundle)
        (f : PhysicalBodyRead S),
      (P : ℝ) ≤ (m : ℝ) / 87 → |γ| ≤ ρ → |b| ≤ ρ →
      sameNativeWeakCurvature S y F →
      ((fun q => f q) =ᵐ[S.measure] readOriginalFullCurvature S F) →
      nativeKappa S y (4 * (P : ℝ) * freq^2) →
      (1 - γ^2) * (‖f‖^2 / 2) ≤ 4 * Real.pi^2 * (4 * (P : ℝ) * freq^2) + 2 * (1/2 : ℝ)^2 * b^2 →
      let T := fun s : Set (NativeP S) => ∫ q in s, ‖f q‖^2 / 2 ∂S.measure
      let Q := fun s : Set (NativeP S) => 4 * Real.pi^2 *
        (∫ q in s, ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F q ∂S.measure)
      ∀ U : ℕ → Set (NativeP S), Antitone U →
      (∀ i, i < N → T (U i) - T (U (i+1)) ≤ θ →
        ∃ (s : Set (NativeP S)) (σ k l : ℤ),
          U (i+1) ⊆ s ∧ s ⊆ U i ∧ |σ| ≤ 1 ∧
          |Q s - 2 * Real.pi^2 * ((σ : ℝ) * x.phaseAction + 2 * (k : ℝ) + 4 * freq * (l : ℝ))| ≤ δ) →
      T (U N) < η := by
  intro m hm
  obtain ⟨a, ha, hw, hwpos, hl, hu, control⟩ :=
    one_original_small_drop_cut_controls_all_nested_energy_tails m hm
  let freq : ℝ := a
  refine ⟨a, ha, hw, hwpos, hl, hu, ?_⟩
  intro η hη
  obtain ⟨ρ, δ, hr, hr1, hd, bound⟩ := control η hη
  refine ⟨ρ, δ, hr, hr1, hd, ?_⟩
  intro θ hθ
  obtain ⟨N, hN, tails⟩ := bound θ hθ
  refine ⟨N, hN, ?_⟩
  intro K disk ν S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hν hGeom hNormal hFlat hFrames P γ b y F f hP hg hb hRepr hf hv hY
  intro T Q U hU cuts
  obtain ⟨_, _, _, hMono, regions⟩ :=
    the_original_charge_defect_on_every_region_is_bounded_by_the_global_error
      S hν hGeom hNormal hFlat hFrames y F hRepr f (4 * (P : ℝ) * freq^2) γ b hf hv hY
  have hAnti : Antitone (fun i => T (U i)) := fun _ _ hij => hMono (hU hij)
  have hEnergy (i : ℕ) : 0 ≤ T (U i) ∧ T (U i) ≤ ‖f‖^2 / 2 :=
    ⟨(regions (U i)).1, (regions (U i)).2.1⟩
  refine (tails P γ b (‖f‖^2 / 2) hP hg hb hY (fun i => T (U i)) hAnti hEnergy ?_).1
  intro i hi hdrop
  obtain ⟨s, σ, k, l, hinner, houter, hσ, hperiod⟩ := cuts i hi hdrop
  obtain ⟨_, _, _, hnonneg, _, herror⟩ := regions s
  exact ⟨T s, Q s, σ, k, l, hMono hinner, hMono houter, hnonneg, herror, hσ, hperiod⟩

end KnotHolonomy.ProofExecution20261113.OriginalNestedPhysicalRegionsNeedOnlyOneSmallDropPeriod
