import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredAffineCoreGraphUsesItsPublishedProjection
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureTransformsUnderItsActualGauge
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeActionGivesItsLocalQuotientTopology
import KnotHolonomy.ProofExecution20261113.AdjointNativeGraph
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakGaugeDomainIsExactlyItsClosedNativeGraph

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000
set_option linter.unusedVariables false
namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredAdmissionFromCompactWeakJets
universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- The endomorphism frame used by the published maximal weak gauge theorem. -/
def EndFrameMeasurable (S : ASDSetup.Raw.{u} disk ν omega) : Prop :=
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.endGeometry.fiberBundle
  letI := S.endGeometry.vectorBundle
  letI := S.endGeometry.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let X := ASDWeightedGauge.EndModel
  let Y := ASDWeightedGauge.EndFiber S.bundle
  ∀ a : P, @Measurable P (X →L[ℝ] X) (borel P) (borel (X →L[ℝ] X))
    (fun q => ((trivializationAt X Y q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt X Y a).symmL ℝ q))

/-- The remaining compact-to-core inclusion in the original physical weak jet space. -/
def CompactWeakJetsInCoreClosure (S : ASDSetup.Raw.{u} disk ν omega) (degree order : ℕ) : Prop :=
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  let D := S.nativeAdjoint
  let F := ASDAdjoint.AdjointModel
  let b := ASDDomains.coefficientBasis
  let Weak := CovariantWeakSobolev.WeakJetWitness (n := 4) (V := ASDAdjoint.Fiber E)
    F g D.val b μ (fun _ => 1) degree order
  let jet := CovariantWeakSobolev.weakJetLpMap (n := 4) (V := ASDAdjoint.Fiber E)
    F g D.val b μ (fun _ => 1) degree order
  ∀ (C : Set (Completion.Ambient disk)), IsCompact C → ∀ T : Weak,
    (∀ j, ∀ᵐ q ∂μ, q.val ∉ C → T.val j q = 0) →
    jet T ∈ ASDDomains.SobolevJetSet E J S.atlas g μ S.reference.val.val D degree order

/-- The seven fields of domain and gauge admission outside the three slots used here. -/
structure RemainingDomainGauge (S : ASDSetup.Raw.{u} disk ν omega) : Prop where
  deformation : S.SobolevAdmissionOutput 1 S.order S.weight
  scalarTarget : S.SobolevAdmissionOutput 0 (S.order-1) S.weight
  selfDualTarget : S.SobolevAdmissionOutput 2 (S.order-1) S.weight
  gauge_faithful : ASDWeightedGauge.GaugeJetFaithfulGoal S.bundle S.endGeometry
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order
  gauge_group : ASDWeightedGauge.GroupAdmissionGoal S.bundle S.endGeometry
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order
  gauge_action : ASDWeightedGauge.OriginalActionGoal S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd
  original_orbits : ASDWeightedGauge.OrbitEquivalenceGoal S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1)

set_option linter.style.haveILetI false in
private theorem unit_sobolev_from_weak_inclusion
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (degree order : ℕ) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : MeasurableSpace P := borel P
    CovariantWeakSobolev.MaximalWeakJetSet (n := 4) (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis S.measure (fun _ => 1) degree order ⊆
    ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree order →
    S.SobolevAdmissionOutput degree order (fun _ => 1) := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : MeasurableSpace P := borel P
  intro hWeakToCore
  let readClosed :=
    OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness.the_same_original_closed_adjoint_jets_are_actual_weak_jets
      S hGeom degree order
  refine ⟨?_, ?_, AdjointZeroJetFaithfulness.zeroJetFaithfulGoal
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val
    S.nativeAdjoint degree order hGeom.volume, ?_⟩
  · let e := AdjointNativeGraph.oldCompletionEquiv S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree order
    refine ⟨e, fun a => ?_⟩
    apply Subtype.ext
    exact UniformSpace.Completion.extension_coe
      (show Isometry (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint degree order) from
        Isometry.of_dist_eq (fun _ _ => rfl)).uniformContinuous a
  · apply Set.Subset.antisymm _ hWeakToCore
    intro z hz
    obtain ⟨T, _, hjet, _⟩ := readClosed ⟨z, hz⟩
    exact ⟨T, hjet⟩
  · intro x
    obtain ⟨T, _, _, hphysical⟩ := readClosed x
    exact ⟨fun q => (1 : ℝ) • T.val 0 q, hphysical (fun _ => 1)⟩

theorem same_raw_gauge_maximal :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let FrameTan := TangentSpace (𝓡 4) (M := P);
  0 < ν → S.GeometryConditions →
  (∀ a : P, @Measurable P (Model 4 →L[ℝ] Model 4) (borel P) (borel (Model 4 →L[ℝ] Model 4))
    (fun q => ((trivializationAt (Model 4) FrameTan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) FrameTan q).symmL ℝ q))) →
  EndFrameMeasurable S →
  ASDWeightedGauge.OriginalWeakDomainAgreementGoal S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order := by
  intro K disk ν omega S G P FrameTan hν hGeom hTan hEnd
  exact OriginalASDWeakGaugeDomainIsExactlyItsClosedNativeGraph.the_original_maximal_weak_gauge_domain_is_exactly_the_closed_native_positive_jet_graph
    S hν hGeom hTan hEnd

set_option linter.style.haveILetI false in
theorem measured_admission_and_quotient_of_compact_weak_inclusions :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let normalConvention : Prop :=
    let D := S.metricData;
    letI := G.surfaceCharts;
    letI := G.surfaceManifold;
    let chartNormalFrame := fun (C : ASDGeometry.AdaptedNormalChart G)
        (p : Completion.Surface disk) (i : Fin 2) =>
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart
        (C.chart.symm (Completion.surfaceMap disk p))
        (EuclideanSpace.basisFun (Fin 4) ℝ ⟨i.val + 2, by omega⟩);
    let axisCoordinates := fun x : Model 2 =>
      x 0 • EuclideanSpace.basisFun (Fin 4) ℝ 0 +
        x 1 • EuclideanSpace.basisFun (Fin 4) ℝ 1;
    let quarterTurn := fun v : Model 2 =>
      -(v 1) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 1;
    let normalTransition := fun (C C' : ASDGeometry.AdaptedNormalChart G) (x : Model 2) =>
      ASDGeometry.normalProjection.comp
        ((fderiv ℝ (fun z => C'.chart.symm (C.chart z)) (axisCoordinates x)).comp
          ASDGeometry.normalInclusion);
    let baseTransition := fun (C C' : ASDGeometry.AdaptedNormalChart G) (x : Model 2) =>
      ASDGeometry.baseCoordinates (C'.chart.symm (C.chart (axisCoordinates x)));
    let positiveOrthogonal := fun A : Model 2 →L[ℝ] Model 2 =>
      (∀ v w, inner ℝ (A v) (A w) = inner ℝ v w) ∧
      let e := EuclideanSpace.basisFun (Fin 2) ℝ;
      (A (e 0)) 0 * (A (e 1)) 1 - (A (e 0)) 1 * (A (e 1)) 0 = 1;
    (∀ s : Completion.Surface disk,
      let C := D.normalCharts s;
      ∀ p : Completion.Surface disk, Completion.surfaceMap disk p ∈ C.chart.target →
      ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
        0 < G.surfaceOrientation.topForm p v →
        0 < G.ambientOrientation.topForm (Completion.surfaceMap disk p)
          ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap disk) p (v 0),
            mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap disk) p (v 1),
            chartNormalFrame C p 0, chartNormalFrame C p 1]) ∧
    (∀ s t : Completion.Surface disk, ∀ x : Model 2,
      axisCoordinates x ∈ (D.normalCharts s).chart.source →
      (D.normalCharts s).chart (axisCoordinates x) ∈ (D.normalCharts t).chart.target →
      let A := normalTransition (D.normalCharts s) (D.normalCharts t);
      let b := baseTransition (D.normalCharts s) (D.normalCharts t);
      positiveOrthogonal (A x) ∧ ∀ v w : Model 2,
        (fderiv ℝ A x v) w +
          (D.normalConnections t (b x) (fderiv ℝ b x v)) • quarterTurn (A x w) =
        (D.normalConnections s x v) • A x (quarterTurn w));
  0 < ν → S.GeometryConditions → normalConvention → S.BoundaryIsFlat →
  let FrameZ := Model 4;
  let FrameTan := TangentSpace (𝓡 4) (M := P);
  let FiberMap := ad →L[ℝ] ad;
  let TangentMap := FrameZ →L[ℝ] FrameZ;
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad (ASDAdjoint.Fiber E) q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan q).symmL ℝ q))) →
  EndFrameMeasurable S →
  ASDWeightedGauge.OriginalWeakDomainAgreementGoal S.bundle S.endGeometry S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order ∧
    S.UnperturbedPDEAdmissionOutput ∧
    (CompactWeakJetsInCoreClosure S 1 (S.order - 1) →
     CompactWeakJetsInCoreClosure S 2 (S.order - 2) →
      S.SobolevAdmissionOutput 1 (S.order - 1) (fun _ => 1) ∧
      S.SobolevAdmissionOutput 2 (S.order - 2) (fun _ => 1) ∧
      (RemainingDomainGauge S →
        S.OriginalAdmissionOutput ∧ S.GaugeComparisonOutput ∧
        IsOpenMap (fun a : S.Solution => (Quot.mk _ a : S.ModuliCoequalizer)))) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad normalConvention hν hGeom hNormal hFlat
    FrameZ FrameTan FiberMap TangentMap hMeasured hEnd
  have hGauge := same_raw_gauge_maximal S hν hGeom (fun a => (hMeasured a).2.2.2) hEnd
  obtain ⟨Φ, hCont, hGraph, _, _, hPDE⟩ :=
    OriginalASDMeasuredAffineCoreGraphUsesItsPublishedProjection.the_same_original_measured_projection_gives_its_closed_core_graph_and_weak_equation
      S hν hGeom hNormal hFlat hMeasured
  have hpde : S.UnperturbedPDEAdmissionOutput := by
    refine ⟨hFlat, ⟨Φ, hCont, hGraph⟩, hPDE, ?_⟩
    intro a b hab
    obtain ⟨_, _, _, _, hw⟩ :=
      OriginalASDWeakCurvatureTransformsUnderItsActualGauge.the_same_original_weak_curvatures_and_equations_transform_under_the_gauge_witness
        S hGeom a b hab
    exact (hPDE a).trans (hw.trans (hPDE b).symm)
  refine ⟨hGauge, hpde, ?_⟩
  intro hCompactConfiguration hCompactEquation
  obtain ⟨_, _, χ, _, _, _, _, hχ, _, hCut⟩ :=
    OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports.the_same_original_adjoint_weak_jets_cut_to_actual_compact_supports
      S hGeom hMeasured
  have sobolevOfCompactClosure (degree order : ℕ) (hCompact : CompactWeakJetsInCoreClosure S degree order) :
      S.SobolevAdmissionOutput degree order (fun _ => 1) := by
    apply unit_sobolev_from_weak_inclusion S hGeom degree order
    rintro z ⟨T, rfl⟩
    obtain ⟨_, _, hApprox⟩ := hCut degree order
    obtain ⟨Tn, _, hSupport, _, _, hLimit⟩ := hApprox T
    apply isClosed_closure.mem_of_tendsto hLimit
    exact Filter.Eventually.of_forall fun n =>
      hCompact (tsupport (χ n)) (hχ n).2.1 (Tn n)
        (fun j => Filter.Eventually.of_forall (hSupport n j))
  have hConfiguration := sobolevOfCompactClosure 1 (S.order - 1) hCompactConfiguration
  have hEquation := sobolevOfCompactClosure 2 (S.order - 2) hCompactEquation
  refine ⟨hConfiguration, hEquation, ?_⟩
  intro R
  have D : S.OriginalDomainGaugeAdmissionOutput :=
    { configuration := hConfiguration
      equation := hEquation
      deformation := R.deformation
      scalarTarget := R.scalarTarget
      selfDualTarget := R.selfDualTarget
      gauge_maximal := hGauge
      gauge_faithful := R.gauge_faithful
      gauge_group := R.gauge_group
      gauge_action := R.gauge_action
      original_orbits := R.original_orbits }
  refine ⟨⟨D, hpde⟩, ⟨D.original_orbits, hpde.invariant⟩, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, hTopology⟩ :=
    OriginalASDActualGaugeActionGivesItsLocalQuotientTopology.the_same_original_weak_gauge_action_is_affine_and_gives_its_local_quotient.{u,0}
      S hGeom D.gauge_action
  exact (hTopology D.original_orbits hpde.invariant).1

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredAdmissionFromCompactWeakJets
