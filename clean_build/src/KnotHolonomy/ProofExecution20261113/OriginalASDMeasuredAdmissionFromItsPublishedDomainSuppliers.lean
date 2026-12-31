import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredAdmissionFromCompactWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSameMeasuredRawHasItsGaugeAdmission
import KnotHolonomy.ProofExecution20261113.OriginalASDFiniteCompactAdjointPartitionGivesSameSobolevAdmission

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
  KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
  KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
  ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
  KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
  KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredAdmissionFromCompactWeakJets

open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000
set_option linter.unusedVariables false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredAdmissionFromItsPublishedDomainSuppliers

universe u

set_option linter.style.haveILetI false in
/-- The original admission, gauge comparison, and open quotient map on the same raw data,
given its original normal convention, flat boundary, and measurable frame transitions. -/
theorem the_same_original_measured_raw_admits_its_domain_gauge_and_quotient :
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
  S.OriginalAdmissionOutput ∧ S.GaugeComparisonOutput ∧
    IsOpenMap (fun a : S.Solution => (Quot.mk _ a : S.ModuliCoequalizer)) := by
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
    FrameZ FrameTan FiberMap TangentMap hFrames hEnd
  have hSob : ∀ (degree order : ℕ) (φ : P → ℝ), S.SobolevAdmissionOutput degree order φ :=
    OriginalASDFiniteCompactAdjointPartitionGivesSameSobolevAdmission.the_same_original_adjoint_core_equals_the_actual_maximal_weak_domain
      S hν hGeom hFrames
  have hCompact (degree order : ℕ) : CompactWeakJetsInCoreClosure S degree order := by
    intro C _hC T _hSupport
    have hMax := (hSob degree order (fun _ => 1)).maximal
    unfold ASDDomains.MaximalWeakIdentificationGoal at hMax
    rw [hMax]
    exact ⟨T, rfl⟩
  obtain ⟨_, _, hCompose⟩ := measured_admission_and_quotient_of_compact_weak_inclusions
    S hν hGeom hNormal hFlat hFrames hEnd
  obtain ⟨_, _, hQuotient⟩ := hCompose (hCompact 1 (S.order - 1)) (hCompact 2 (S.order - 2))
  obtain ⟨hFaithful, hGroup, hAction, hOrbits⟩ :=
    OriginalASDSameMeasuredRawHasItsGaugeAdmission.same_raw_gauge_admission
      S hGeom hFrames hEnd
  exact hQuotient
    ⟨hSob 1 S.order S.weight, hSob 0 (S.order - 1) S.weight,
     hSob 2 (S.order - 1) S.weight, hFaithful, hGroup, hAction, hOrbits⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredAdmissionFromItsPublishedDomainSuppliers
