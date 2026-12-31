import KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryConnectionChartReturnsItsOwnClosedNativeEstimateOnTheActualUnscaledLifts
import KnotHolonomy.ProofExecution20261113.OriginalAllTheActualClosedGaugeRepresentativesHaveTheSamePhysicalCompactJetBounds
import KnotHolonomy.ProofExecution20261113.OriginalTheSameTwoPhysicalVolumeComparisonsApplyOnEveryActualCompactLift

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
open OriginalAllTheActualClosedGaugeRepresentativesHaveTheSamePhysicalCompactJetBounds
set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalTheActualSmoothOrbifoldCoreBoundsEachSlotOfTheSameClosedPhysicalConnection OriginalActedMatrixReadingsInTheTrueLiftGiveTheStrongUnscaledNativeOrderedGerms OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (FullRead)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots (fullTensorCoefficients)
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 1310000000
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalTheSameTwoPhysicalVolumeComparisonsApplyOnEveryActualCompactLift OriginalEveryOrdinaryConnectionChartReturnsItsOwnClosedNativeEstimateOnTheActualUnscaledLifts

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryLocalStrongMatrixLiftsGiveThePhysicalConfigurationCauchyEstimate

universe u

theorem the_actual_ordinary_acted_connection_has_all_unweighted_native_slots_cauchy_over_the_same_compact_patch :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let b := ASDDomains.coefficientBasis
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let V := Model 4
    let M := Completion.Ambient disk
    let e := fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)
    S.GeometryConditions → 
    ∀ (a : P) (R : ℝ) (α : V ≃ₜ V) (L : V ≃L[ℝ] V) (Z : Set M) (O : Set V),
      let χ := extChartAt (𝓡 4) a
      let proj := fun z => (χ.symm z).val
      let Y := (α ⁻¹' χ.target) ∩ (proj ∘ α) ⁻¹' Z
      let U := (Subtype.val : P → M) ⁻¹' Z
      let b₀ := χ a
      let T := fun (H : ASDAdjoint.CovariantTensor E 1) (z : V) =>
        (continuousMultilinearCurryFin1 ℝ V ASDAdjoint.AdjointModel).symm
          (anchoredHomRead ASDAdjoint.AdjointModel a H z)
      Metric.closedBall b₀ R ⊆ AdjointTensorChartReadout.chartDomain E J a →
      IsCompact Z → IsCompact Y → (proj ∘ α) '' Y = Z → Y ⊆ O →
      IsOpen O → O ⊆ Metric.ball (0 : V) 1 → α '' O ⊆ Metric.ball b₀ R →
      (∀ z, α z = b₀ + L z) →
      ∀ (u : ℕ → S.Configuration) (H : ℕ → ASDAdjoint.CovariantTensor E 1)
        (c₀ : Fin 4 → ℕ → V → Matrix2) (r : Fin 4 → V → ASDAdjoint.AdjointModel),
        (∀ n, ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) (u n) (H n)) →
        (∀ z ∈ O, ∀ i, StrongReadAt k z (c₀ i)) → (∀ i, ContDiffOn ℝ ∞ (r i) O) →
        (∀ n, ∀ᵐ z ∂(volume : Measure V).restrict O, ∀ i,
          matrixRead (T (H n) (α z) (fun _ => L (e i)) + r i z) = c₀ i n z) →
        ∀ j : Fin (k+1),
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m' ≥ N, ∀ n ≥ N,
          eLpNorm (fun p => (u m').val j p - (u n).val j p) 2 (μ.restrict U) < ENNReal.ofReal ε := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel _
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ g b A₀ D₀ k V M e hg a R α L Z O χ proj Y U b₀ T
    hDomain hZ hY hproj hYO ho hO hImage hα u H c₀ r hPhys hStrong hr hMatrix j
  let W := Metric.ball (0 : V) R
  let θ := fun z : V => b₀ + z
  let q := fun z : V => χ.symm (θ z)
  let K := (fun z => α z - b₀) '' Y
  have hTarget : Metric.closedBall b₀ R ⊆ χ.target := fun _ hz => (hDomain hz).1
  have hBorel : @MeasurableSet P (borel P) U := by
    let _ : BorelSpace P := ⟨rfl⟩
    have hclosed : @IsClosed P _ ((Subtype.val : P → M) ⁻¹' Z) :=
      hZ.isClosed.preimage continuous_subtype_val
    exact IsClosed.measurableSet (α := P) hclosed
  obtain ⟨_, hK, hKW, hq, hac, c, hct, hbound⟩ :=
    (the_ordinary_and_branched_lifts_of_the_same_compact_base_set_supply_their_physical_comparison
      S hg).1 a R α Z hTarget hZ hY hproj ((Set.image_mono hYO).trans hImage)
  have hcl : closure W ⊆ Metric.closedBall (0 : V) R :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hc : IsCompact (closure W) :=
    (isCompact_closedBall (0 : V) R).of_isClosed_subset isClosed_closure hcl
  have hs : closure W ⊆ θ ⁻¹' AdjointTensorChartReadout.chartDomain E J a := by
    intro z hz
    apply hDomain
    change dist (b₀ + z) b₀ ≤ R
    rw [dist_eq_norm, add_sub_cancel_left]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hcl hz
  obtain ⟨read,D,hD,hweak,hzero,hest⟩ :=
    the_original_ordinary_tensor_and_all_smooth_core_jets_use_one_bounded_family_of_unscaled_ordered_reads
      S hg a W K j Metric.isOpen_ball hc hs hK hKW
  have hLift : K ⊆ (fun z => (0 : V) + L z) '' O := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨z,hYO hz,?_⟩
    change (0 : V) + L z = α z - b₀
    rw [hα z, add_sub_cancel_left, zero_add]
  refine the_unweighted_native_slots_of_the_actual_acted_sequence_are_cauchy_on_each_true_lifted_compact_patch
    S U W K q c D j hBorel hK hq hac hct hD hbound read hest u (0 : V) L O
    (fun n y => T (H n) (θ y)) c₀ r Metric.isOpen_ball hKW ho hO hLift
    (fun n => hweak _) (fun n => hzero (u n) (H n) (hPhys n)) hStrong hr ?_
  intro n
  filter_upwards [hMatrix n] with z hz
  intro i
  have he : θ (0 + L z) = α z := by
    rw [zero_add]
    exact (hα z).symm
  rw [he]
  exact hz i

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryLocalStrongMatrixLiftsGiveThePhysicalConfigurationCauchyEstimate
