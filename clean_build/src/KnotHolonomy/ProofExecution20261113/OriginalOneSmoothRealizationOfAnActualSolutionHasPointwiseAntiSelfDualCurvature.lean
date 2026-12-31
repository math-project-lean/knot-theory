import KnotHolonomy.ProofExecution20261113.OriginalTheVerySameSmoothAxisIsParallelAndOfConstantLengthEverywhere
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 470000000
set_option maxRecDepth 131000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators Classical
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces (sameNativeWeakCurvature)
open private section_eq_of_ae from
  KnotHolonomy.ProofExecution20261113.OriginalTheVerySameSmoothAxisIsParallelAndOfConstantLengthEverywhere
open private actual_affine_curvature_representation actual_reference_curvature_is_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
open private actual_smooth_step_is_weak from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private curvature_unique smooth_test_through from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmoothRealizationOfAnActualSolutionHasPointwiseAntiSelfDualCurvature

universe u

/-- Evaluation on smooth tangent fields is a continuous section of the adjoint
bundle. In particular this assertion uses the bundle topology at moving points. -/
private theorem evaluated_two_form_continuous
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let ad := ASDAdjoint.AdjointModel
    ∀ B : ASDClosedGraph.TwoForm E,
    CovariantSobolev.SmoothTensor ad (fun p => (B p).toContinuousMultilinearMap) →
    ∀ Y : Fin 2 → CovariantSobolev.VectorField (n := 4) (M := P),
    (∀ i, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p, Y i p⟩ : TangentBundle (𝓡 4) P))) →
    Continuous (fun p => (⟨p, B p (fun i => Y i p)⟩ :
      TotalSpace ad (ASDAdjoint.Fiber E))) := by
  intro P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro ad B hB Y hY
  let T : ASDAdjoint.CovariantTensor E 2 := fun p => (B p).toContinuousMultilinearMap
  have hOn := (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J T).mp
    hB Set.univ isOpen_univ Y (fun i => (hY i).contMDiffOn)
  exact continuousOn_univ.mp hOn.continuousOn

/-- Use actual sections through each prescribed pair. The almost everywhere
identity is only evaluated on a fixed family of fields at a time. -/
private theorem smooth_two_form_vanishes
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace P := borel P
    let ad := ASDAdjoint.AdjointModel
    ∀ (μ : Measure P) [Measure.IsOpenPosMeasure μ] (B : ASDClosedGraph.TwoForm E),
    CovariantSobolev.SmoothTensor ad (fun p => (B p).toContinuousMultilinearMap) →
    (∀ᵐ p ∂μ, B p = 0) → B = 0 := by
  classical
  intro P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro ad μ hμ B hB hae
  funext q
  apply ContinuousAlternatingMap.ext
  intro v
  have hThrough (i : Fin 2) :
      ∃ X : CovariantSobolev.VectorField (n := 4) (M := P),
        ContMDiff (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) P)) ∧ X q = v i :=
    smooth_test_through (F := Model 4) (E := TangentSpace (𝓡 4)) q (v i)
  choose Y hY hYq using hThrough
  let s : ASDAdjoint.Section E := fun p => B p (fun i => Y i p)
  have hs : Continuous (fun p => (⟨p, s p⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) :=
    evaluated_two_form_continuous E J B hB Y hY
  have hz : Continuous (fun p => (⟨p, (0 : ASDAdjoint.Fiber E p)⟩ :
      TotalSpace ad (ASDAdjoint.Fiber E))) :=
    Bundle.Trivialization.continuous_zeroSection ℝ
  have hs0 : ∀ᵐ p ∂μ, s p = 0 := by
    filter_upwards [hae] with p hp
    change B p (fun i => Y i p) = 0
    exact congrArg (fun L : TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E p =>
      L (fun i => Y i p)) hp
  have hq : B q (fun i => Y i q) = 0 :=
    section_eq_of_ae (F := ad) (V := ASDAdjoint.Fiber E) s (fun _ => 0) hs hz hs0 q
  have hv : (fun i => Y i q) = v := funext hYq
  rw [hv] at hq
  exact hq

/-- Compare the two weak identities before projecting to the self-dual part.
Their representatives, first jets and reference forms can all be different. -/
private theorem weak_curvatures_agree
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (x : S.Configuration) (F H : ASDClosedGraph.TwoForm S.bundle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    sameNativeWeakCurvature S x F → sameNativeWeakCurvature S x H →
    ∀ᵐ q ∂S.measure, F q = H q := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  rintro ⟨a, da, R, ha, hda, hR, hF⟩ ⟨b, db, Q, hb, hdb, hQ, hH⟩
  have hAll :=
    OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration.the_same_original_weak_curvature_is_determined_by_the_completed_configuration
      S hS x a b da db F H R Q ha hb hda hdb hR hQ hF hH
  filter_upwards [hAll] with q hq
  exact hq.2.2

/-- Transfer the unweighted PDE to the curvature of the given realization.
No evaluation of an equivalence class at a chosen point is required. -/
private theorem weak_solution_has_zero_projection_ae
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    let E := S.bundle
    let P := ASDGeometry.Complement S.completion
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let g := S.metricData.metric
    ASDClosedGraph.OriginalPDEAgreementGoal E S.adjoint S.atlas g μ
      S.reference S.nativeAdjoint S.order (fun _ => 1) →
    ∀ (x : S.Solution) (F : ASDClosedGraph.TwoForm E),
    sameNativeWeakCurvature S x.val F →
    ∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F q = 0 := by
  intro E P
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro μ g hPDE x F hF
  obtain ⟨b, db, R, H, hb, hdb, hR, hH, hplus⟩ := (hPDE x.val).mp x.property
  have hWeak : sameNativeWeakCurvature S x.val H := ⟨b, db, R, hb, hdb, hR, hH⟩
  have hEq := weak_curvatures_agree S hS x.val F H hF hWeak
  filter_upwards [hEq, hplus] with q heq hq
  change (1 / 2 : ℝ) • (F q + ASDGeometry.hodgeAt S.completion g q (F q)) = 0
  rw [heq]
  exact hq

/-- Smoothness comes from the actual connection and the given metric Hodge
operator. The metric volume supplies positivity on every nonempty open set. -/
private theorem cartan_projection_vanishes
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    let P := ASDGeometry.Complement S.completion
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace P := borel P
    let E := S.bundle
    let g := S.metricData.metric
    ∀ (U : ASDConfiguration.SmoothSU2Connection E) (F : ASDClosedGraph.TwoForm E),
    ASDClosedGraph.CurvatureRepresents E U.val.val F →
    (∀ᵐ q ∂S.measure, ASDClosedGraph.selfDualPart E g F q = 0) →
    ASDClosedGraph.selfDualPart E g F = 0 := by
  intro P
  let G := S.completion
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  let _ : SecondCountableTopology P := ASDGeometry.complementSecondCountable G
  let _ : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  let _ : SigmaCompactSpace P := inferInstance
  intro E g U F hF hae
  let J := S.adjoint
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let μ := S.measure
  let _ : Measure.IsOpenPosMeasure μ :=
    OriginalASDMetricVolumeHasFullSupport.the_same_original_metric_volume_is_positive_on_every_nonempty_open_set
      G g μ hS.volume
  have hSmooth : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
      (fun q => (F q).toContinuousMultilinearMap) :=
    actual_reference_curvature_is_smooth E J U F hF
  have hHodge :=
    OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms.the_same_original_metric_hodge_respects_its_physical_frames_and_orbifold_two_forms
      S hS.metric.1 hS F
  have hProjected : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
      (fun q => (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap) :=
    hHodge.2.1 hSmooth
  exact smooth_two_form_vanishes E J μ (ASDClosedGraph.selfDualPart E g F) hProjected hae

/-- The affine Cartan formula and the weak first jet are attached to the
same physical representative of the input configuration. -/
private theorem physical_affine_curvature
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let g := S.metricData.metric
    ∀ (x : S.Configuration) (α : ASDAdjoint.CovariantTensor E 1),
    ASDDomains.PhysicalRealization E J S.atlas g S.measure S.reference.val.val
      S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x α →
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel α →
    ∃ (U : ASDConfiguration.SmoothSU2Connection E) (F : ASDClosedGraph.TwoForm E),
      U.val.val = ASDAdjoint.addToConnection E S.reference.val.val α ∧
      ASDClosedGraph.CurvatureRepresents E U.val.val F ∧
      sameNativeWeakCurvature S x F := by
  intro G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro g x α hPhys hα
  let P := ASDGeometry.Complement G
  let D := S.nativeAdjoint
  obtain ⟨Fref, hFref, _, hrefCartan⟩ :=
    OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction.the_same_original_reference_curvature_and_affine_connection_have_their_literal_cartan_action S
  obtain ⟨U, _, _, hU, _, _, _, _⟩ :=
    OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature.the_same_smooth_adjoint_correction_has_its_actual_native_curvature S α hα
  obtain ⟨F, hF, hPoint⟩ :=
    actual_affine_curvature_representation.{u,0} E J g S.reference D Fref α hα (hrefCartan α hα)
  have hCartan : ASDClosedGraph.CurvatureRepresents E U.val.val F := hU.symm ▸ hF
  let β := AdjointFirstCovariantTensor.firstTensor E J g D.val α hα
  have hWeakD :
      CovariantWeakSobolev.WeakCovariantDerivative ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis α β := actual_smooth_step_is_weak S α hα
  have hβ (q : P) (v : Fin 2 → TangentSpace (𝓡 4) q) :
      β q v = CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val α 1 q v :=
    congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D.val α hα q) v
  refine ⟨U, F, hU, hCartan, α, β, Fref, hPhys, hWeakD, hFref, ?_⟩
  exact Filter.Eventually.of_forall fun q v w s => by
    have hh := hPoint q v w s
    dsimp only at hh
    rw [← hβ q ![v,w], ← hβ q ![w,v]] at hh
    exact hh

theorem one_smooth_realization_of_an_actual_solution_has_pointwise_anti_self_dual_curvature :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let ad := ASDAdjoint.AdjointModel
    let g := S.metricData.metric
    S.GeometryConditions →
    ASDClosedGraph.OriginalPDEAgreementGoal E J S.atlas g μ
      S.reference S.nativeAdjoint S.order (fun _ => 1) →
    ∀ (x : S.Solution) (α : H), Phys x.val α → CovariantSobolev.SmoothTensor ad α →
    ∃ (U : ASDConfiguration.SmoothSU2Connection E) (F : ASDClosedGraph.TwoForm E),
      U.val.val = ASDAdjoint.addToConnection E S.reference.val.val α ∧
      ASDClosedGraph.CurvatureRepresents E U.val.val F ∧
      sameNativeWeakCurvature S x.val F ∧ ASDClosedGraph.selfDualPart E g F = 0 ∧
      (∀ Z : ASDClosedGraph.TwoForm E, ASDClosedGraph.CurvatureRepresents E U.val.val Z → Z = F) := by
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel P
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ k H Phys ad g hS hPDE x α hPhys hα
  obtain ⟨U, F, hU, hF, hNative⟩ := physical_affine_curvature S x.val α hPhys hα
  have hae : ∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F q = 0 :=
    weak_solution_has_zero_projection_ae S hS hPDE x F hNative
  have hZero := cartan_projection_vanishes S hS U F hF hae
  refine ⟨U, F, hU, hF, hNative, hZero, ?_⟩
  intro Z hZ
  exact curvature_unique E U.val.val Z F hZ hF

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let ad := ASDAdjoint.AdjointModel
    let g := S.metricData.metric
    S.GeometryConditions →
    ASDClosedGraph.OriginalPDEAgreementGoal E J S.atlas g μ
      S.reference S.nativeAdjoint S.order (fun _ => 1) →
    ∀ (x : S.Solution) (α : H), Phys x.val α → CovariantSobolev.SmoothTensor ad α →
    ∃ (U : ASDConfiguration.SmoothSU2Connection E) (F : ASDClosedGraph.TwoForm E),
      U.val.val = ASDAdjoint.addToConnection E S.reference.val.val α ∧
      ASDClosedGraph.CurvatureRepresents E U.val.val F ∧
      sameNativeWeakCurvature S x.val F ∧ ASDClosedGraph.selfDualPart E g F = 0 ∧
      (∀ Z : ASDClosedGraph.TwoForm E, ASDClosedGraph.CurvatureRepresents E U.val.val Z → Z = F) := one_smooth_realization_of_an_actual_solution_has_pointwise_anti_self_dual_curvature.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSmoothRealizationOfAnActualSolutionHasPointwiseAntiSelfDualCurvature
