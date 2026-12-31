import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredSurfaceKeepsItsActualFramedReduction
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Bundle
open KnotHolonomy.ProofExecution20261113
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredSourceRetainsItsActualOrientedReference

universe u

private theorem reweighted_source_keeps_its_framed_reduction
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (R : ASDSetup.Raw.{u} d ν omega)
    (hGeometry : R.GeometryConditions)
    (hNormal : ASDNormalConventions.PositiveNormalConvention R)
    (hEnds : ASDCharacteristicNumbers.ReductionEndCondition R.bundle R.normalReduction)
    (hReads : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads R) :
        ∀ (δ : Bool → ℝ) (φ : ASDGeometry.Complement R.completion → ℝ),
          let T := EndpointIndexContracts.withWeight R δ φ
          T.GeometryConditions ∧ ASDNormalConventions.PositiveNormalConvention T ∧
          ASDCharacteristicNumbers.ReductionEndCondition T.bundle T.normalReduction ∧
          OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads T ∧ T.Configuration = R.Configuration ∧ T.Solution = R.Solution ∧
          (T.BoundaryIsFlat ↔ R.BoundaryIsFlat) ∧
          (∀ m : ℕ,
            ASDLinearization.SourceSet T.bundle T.adjoint T.atlas T.metricData.metric
              T.measure T.reference T.nativeAdjoint m =
              ASDLinearization.SourceSet R.bundle R.adjoint R.atlas R.metricData.metric
                R.measure R.reference R.nativeAdjoint m ∧
            ASDLinearization.TargetSet T.bundle T.adjoint T.atlas T.metricData.metric
              T.measure T.reference T.nativeAdjoint m =
              ASDLinearization.TargetSet R.bundle R.adjoint R.atlas R.metricData.metric
                R.measure R.reference R.nativeAdjoint m) := by
  intro δ φ T
  have hT : T.GeometryConditions :=
    ⟨hGeometry.order_admissible, hGeometry.metric, hGeometry.volume,
      hGeometry.ambient_smooth, hGeometry.ambient_su2, hGeometry.parallelReduction,
      hGeometry.angular, hGeometry.normalReference, hGeometry.ends,
      hGeometry.atlasReduction, hGeometry.coverConnection⟩
  exact ⟨hT, hNormal, hEnds, hReads, rfl, rfl, Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩

private theorem actual_reduced_fibers
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S R : ASDSetup.Raw.{u} d ν omega)
    (hF : R.bundle.AmbientFiber = S.bundle.AmbientFiber)
    (hRange : ∀ (s : Completion.Surface d)
        (v : S.bundle.AmbientFiber (Completion.surfaceMap d s)),
      (cast (congrFun hF.symm (Completion.surfaceMap d s)) v ∈
        LinearMap.range (ASDCharacteristicNumbers.surfaceProjection R.bundle R.normalReduction s).toLinearMap) ↔
      v ∈ LinearMap.range (ASDCharacteristicNumbers.surfaceProjection S.bundle S.normalReduction s).toLinearMap) :
    ∀ s : Completion.Surface d,
      ∃ e : ASDCharacteristicNumbers.ReducedFiber S.bundle S.normalReduction s ≃ ASDCharacteristicNumbers.ReducedFiber R.bundle R.normalReduction s,
        (∀ v, (e v).val = cast (congrFun hF.symm (Completion.surfaceMap d s)) v.val) ∧
        (∀ w, (e.symm w).val = cast (congrFun hF (Completion.surfaceMap d s)) w.val) := by
  intro s
  let h := congrFun hF.symm (Completion.surfaceMap d s)
  let forward (v : ASDCharacteristicNumbers.ReducedFiber S.bundle S.normalReduction s) :
      ASDCharacteristicNumbers.ReducedFiber R.bundle R.normalReduction s :=
    ⟨cast h v.val, (hRange s v.val).mpr v.property⟩
  let backward (w : ASDCharacteristicNumbers.ReducedFiber R.bundle R.normalReduction s) :
      ASDCharacteristicNumbers.ReducedFiber S.bundle S.normalReduction s :=
    ⟨cast h.symm w.val, (hRange s (cast h.symm w.val)).mp (by
      change cast h (cast h.symm w.val) ∈ _
      have hw : cast h (cast h.symm w.val) = w.val :=
        eq_of_heq ((cast_heq h _).trans (cast_heq h.symm w.val))
      rw [hw]
      exact w.property)⟩
  have left : Function.LeftInverse backward forward := by
    intro v
    apply Subtype.ext
    change cast h.symm (cast h v.val) = v.val
    exact eq_of_heq ((cast_heq h.symm _).trans (cast_heq h v.val))
  have right : Function.RightInverse backward forward := by
    intro w
    apply Subtype.ext
    change cast h (cast h.symm w.val) = w.val
    exact eq_of_heq ((cast_heq h _).trans (cast_heq h.symm w.val))
  exact ⟨⟨forward, backward, left, right⟩, fun _ => rfl, fun _ => rfl⟩

theorem the_measured_source_retains_its_actual_oriented_reference :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S →
    ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction →
    let G := S.completion
    let A := G.ambientCharts
    let W := Completion.Ambient d
    let P := ASDGeometry.Complement G
    let Z := Model 4
    let outer := Completion.outerEnd d
    let inner := Completion.innerEndMap d
    let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner S.bundle
    let evalAmb {I : Completion.Geometry d} (V : FramedSU2Bundle.{u} d I)
        (C : ASDReference.AmbientConnection V) (s : ∀ p, V.AmbientFiber p)
        (q : W) (v : Z) : V.AmbientFiber q :=
      letI := I.ambientCharts
      C s q v
    let evalRef {I : Completion.Geometry d} (V : FramedSU2Bundle.{u} d I)
        (C : ASDConfiguration.SmoothSU2Connection V) (s : ASDConfiguration.Section V)
        (q : ASDGeometry.Complement I) (v : Z) : V.Fiber q :=
      letI := I.ambientCharts
      C.val.val s q v
    ∃ (R : ASDSetup.Raw.{u} d ν omega)
      (hF : R.bundle.AmbientFiber = S.bundle.AmbientFiber)
      (hN : R.normalReduction.neighborhood = S.normalReduction.neighborhood)
      (hAdj : ASDAdjoint.Fiber R.bundle = ASDAdjoint.Fiber S.bundle),
      let G' := R.completion
      let B := G'.ambientCharts
      let P' := ASDGeometry.Complement G'
      let newBundle := @FramedSU2BundleData.bundle W _ B outer inner R.bundle
      let dAmb := fun p : W =>
        @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) W _ B Z _ _ Z _ (𝓡 4) W _ A id p
      let dComp := fun q : P' =>
        @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
          (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
          (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
      R.GeometryConditions ∧ ASDNormalConventions.PositiveNormalConvention R ∧
      ASDCharacteristicNumbers.ReductionEndCondition R.bundle R.normalReduction ∧
      OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads R ∧ (S.BoundaryIsFlat → R.BoundaryIsFlat) ∧
      R.boundary = S.boundary ∧ R.order = S.order ∧ R.weight = S.weight ∧
      R.delta = S.delta ∧ R.measure = S.measure ∧ R.cutoff = S.cutoff ∧
      B.atlas = A.atlas ∧ G'.surfaceCharts = G.surfaceCharts ∧
      HEq G'.surfaceOrientation G.surfaceOrientation ∧
      G'.complementOpen = G.complementOpen ∧
        HEq (@NativeSU2Bundle.normedFiber W _ B newBundle)
          (@NativeSU2Bundle.normedFiber W _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.hermitianFiber W _ B newBundle)
          (@NativeSU2Bundle.hermitianFiber W _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.realNormedFiber W _ B newBundle)
          (@NativeSU2Bundle.realNormedFiber W _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.scalarTower W _ B newBundle)
          (@NativeSU2Bundle.scalarTower W _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.totalTopology W _ B newBundle)
          (@NativeSU2Bundle.totalTopology W _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.fiberBundle W _ B newBundle)
          (@NativeSU2Bundle.fiberBundle W _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.complexVectorBundle W _ B newBundle)
          (@NativeSU2Bundle.complexVectorBundle W _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.realVectorBundle W _ B newBundle)
          (@NativeSU2Bundle.realVectorBundle W _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.determinant W _ B newBundle)
          (@NativeSU2Bundle.determinant W _ A oldBundle) ∧
        HEq (@FramedSU2BundleData.outer W _ B outer inner R.bundle) (@FramedSU2BundleData.outer W _ A outer inner S.bundle) ∧
        HEq (@FramedSU2BundleData.inner W _ B outer inner R.bundle) (@FramedSU2BundleData.inner W _ A outer inner S.bundle) ∧
      (∀ (p : W) (v : Fin 4 → Z),
        @SmoothOrientation.topForm 4 W _ B G'.ambientOrientation p v =
        @SmoothOrientation.topForm 4 W _ A G.ambientOrientation p (fun i => dAmb p (v i))) ∧
      (∀ s : Completion.Surface d, (R.metricData.normalCharts s).chart =
        (S.metricData.normalCharts s).chart) ∧
      R.metricData.surfaceMetrics = S.metricData.surfaceMetrics ∧
      R.metricData.normalConnections = S.metricData.normalConnections ∧
      (∀ q : R.normalReduction.neighborhood, HEq (R.normalReduction.projection q)
        (S.normalReduction.projection ⟨q.val, Eq.mp
          (congrArg (fun V : TopologicalSpace.Opens W => q.val ∈ V) hN) q.property⟩)) ∧
        (∀ (s : Completion.Surface d) (v : S.bundle.AmbientFiber (Completion.surfaceMap d s)),
          ASDCharacteristicNumbers.surfaceProjection R.bundle R.normalReduction s (cast (congrFun hF.symm (Completion.surfaceMap d s)) v) =
            cast (congrFun hF.symm (Completion.surfaceMap d s)) (ASDCharacteristicNumbers.surfaceProjection S.bundle S.normalReduction s v)) ∧
        (∀ (s : Completion.Surface d) (v : S.bundle.AmbientFiber (Completion.surfaceMap d s)),
          (cast (congrFun hF.symm (Completion.surfaceMap d s)) v ∈
            LinearMap.range (ASDCharacteristicNumbers.surfaceProjection R.bundle R.normalReduction s).toLinearMap) ↔
          v ∈ LinearMap.range (ASDCharacteristicNumbers.surfaceProjection S.bundle S.normalReduction s).toLinearMap) ∧
      (∀ s : Completion.Surface d,
        ∃ e : ASDCharacteristicNumbers.ReducedFiber S.bundle S.normalReduction s ≃ ASDCharacteristicNumbers.ReducedFiber R.bundle R.normalReduction s,
          (∀ v, (e v).val = cast (congrFun hF.symm (Completion.surfaceMap d s)) v.val) ∧
          (∀ w, (e.symm w).val = cast (congrFun hF (Completion.surfaceMap d s)) w.val)) ∧
      (∀ (s : ∀ p, S.bundle.AmbientFiber p) (q : W) (v : Z),
        let s' := fun p => cast (congrFun hF.symm p) (s p)
        HEq (evalAmb R.bundle R.ambientReference s' q v)
          (evalAmb S.bundle S.ambientReference s q (dAmb q v))) ∧
      (∀ (s : ASDConfiguration.Section S.bundle) (q : P') (v : Z),
        let s' : ASDConfiguration.Section R.bundle := fun p => cast (congrFun hF.symm p.val) (s p)
        HEq (evalRef R.bundle R.reference s' q v)
          (evalRef S.bundle S.reference s q (dComp q v))) ∧
      (∀ q : P', R.angularForm q = (S.angularForm q).comp (dComp q)) ∧
      (∀ (q : P') (v w : Z),
        @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') R.metricData.metric q v w =
        @SmoothMetric.tensor 4 P _ (ASDGeometry.complementCharts G) S.metricData.metric q
          (dComp q v) (dComp q w)) ∧
        (∀ (q : P') (v : Fin 4 → Z),
          ASDGeometry.orientationForm G' q v =
            ASDGeometry.orientationForm G q (fun i => dComp q (v i))) ∧
        (∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
          (q : P') (T : ContinuousAlternatingMap ℝ Z F (Fin 2)),
          let H : ContinuousAlternatingMap ℝ Z F (Fin 2) := ASDGeometry.hodgeAt G S.metricData.metric q T
          (ASDGeometry.hodgeAt G' R.metricData.metric q (T.compContinuousLinearMap (dComp q)) :
            ContinuousAlternatingMap ℝ Z F (Fin 2)) = H.compContinuousLinearMap (dComp q)) ∧
      (∀ (s : Completion.Surface d) (T : ASDAdjoint.Section S.bundle),
        ASDAdjoint.localLift R.bundle (R.atlas.charts s)
          (fun q => cast (congrFun hAdj.symm q) (T q)) =
        ASDAdjoint.localLift S.bundle (S.atlas.charts s) T) ∧
        ∀ (δ : Bool → ℝ) (φ : ASDGeometry.Complement R.completion → ℝ),
          let T := EndpointIndexContracts.withWeight R δ φ
          T.GeometryConditions ∧ ASDNormalConventions.PositiveNormalConvention T ∧
          ASDCharacteristicNumbers.ReductionEndCondition T.bundle T.normalReduction ∧
          OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads T ∧ T.Configuration = R.Configuration ∧ T.Solution = R.Solution ∧
          (T.BoundaryIsFlat ↔ R.BoundaryIsFlat) ∧
          (∀ m : ℕ,
            ASDLinearization.SourceSet T.bundle T.adjoint T.atlas T.metricData.metric
              T.measure T.reference T.nativeAdjoint m =
              ASDLinearization.SourceSet R.bundle R.adjoint R.atlas R.metricData.metric
                R.measure R.reference R.nativeAdjoint m ∧
            ASDLinearization.TargetSet T.bundle T.adjoint T.atlas T.metricData.metric
              T.measure T.reference T.nativeAdjoint m =
              ASDLinearization.TargetSet R.bundle R.adjoint R.atlas R.metricData.metric
                R.measure R.reference R.nativeAdjoint m) := by
  intro K d ν omega S hGeometry hPositive hEnds G A W P Z outer inner oldBundle evalAmb evalRef
  obtain ⟨G', M', E', hF, D', Aref', N', hN, eta',
    hAtlas, hSurfaceCharts, hSurfaceOrientation, hComplement, hNormalCharts, hSurfaceMetrics, hNormalConnections,
    hMetric, hVolume, hNorm, hHerm, hReal, hTower, hTopology, hFiber, hComplex, hVector,
    hDeterminant, hOuter, hInner,
    hProjection, hAction, hRange, hFramed, hAmbientSmooth, hSU2, hParallel, hAngular, hNormalReference, hEndReference,
    hAmbientValue, hReferenceValue, hEtaValue, hMetricValue, hComplementOrientation, hHodge, hTangentBorel⟩ :=
    OriginalASDMeasuredSurfaceKeepsItsActualFramedReduction.the_measured_surface_keeps_its_actual_framed_reduction
      S hGeometry hEnds
  obtain ⟨J', L', hAdj, hReduction, _, _, _, hLocalLift, _, hCoverConnection, hAdjointBorel⟩ :=
    OriginalASDMeasuredRawHasItsActualOrbifoldAdjointData.the_same_measured_raw_keeps_its_actual_orbifold_adjoint_data
      S hGeometry G' E' M' N' Aref' hF hAtlas hNorm hHerm hReal hTower hTopology hFiber hComplex hVector
      hNormalCharts hN hProjection hReferenceValue
  have hSurfaceCovered (s : Completion.Surface d) :
      Completion.surfaceMap d s ∈ (S.metricData.normalCharts s).chart.target := by
    rw [← hGeometry.atlasReduction.1 s]
    exact S.atlas.covers_surface s
  have hAmbientOrientation :=
    OriginalASDComplementOrientationFixesItsActualAmbientOrientation.the_same_complement_orientation_fixes_the_actual_ambient_orientation
      K d G G' S.metricData hAtlas hSurfaceCovered hComplementOrientation
  have hNormalConvention :=
    OriginalASDSamePhysicalNormalsKeepTheirPositiveConvention.the_same_physical_normals_keep_their_positive_convention
      K d G G' S.metricData M' hAtlas hSurfaceCharts hSurfaceOrientation hAmbientOrientation
      hNormalCharts hNormalConnections
  let H' := EndGeometryConstruction.endGeometry E'
  let R : ASDSetup.Raw.{u} d ν omega :=
    { completion := G'
      bundle := E'
      adjoint := J'
      endGeometry := H'
      atlas := L'
      metricData := M'
      measure := S.measure
      reference := Aref'
      nativeAdjoint := NativeAdjointConnectionConstruction.nativeAdjointConnection E' J' Aref'
      nativeEnd := NativeEndConnectionConstruction.nativeEndConnection E' H' Aref'
      order := S.order
      weight := S.weight
      delta := S.delta
      normalReduction := N'
      cutoff := S.cutoff
      angularForm := eta'
      ambientReference := D'
      boundary := S.boundary }
  have hGeometryR : R.GeometryConditions :=
    { order_admissible := hGeometry.order_admissible
      metric := hMetric
      volume := hVolume
      ambient_smooth := hAmbientSmooth
      ambient_su2 := hSU2
      parallelReduction := hParallel
      angular := hAngular
      normalReference := hNormalReference
      ends := hEndReference
      atlasReduction := hReduction
      coverConnection := hCoverConnection }
  have hPositiveR : ASDNormalConventions.PositiveNormalConvention R :=
    ⟨hNormalConvention.1.mpr hPositive.1, hNormalConvention.2.mpr hPositive.2⟩
  have hFrame : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads R := by
    intro a
    obtain ⟨hAdjointForward, hAdjointBack⟩ := hAdjointBorel a
    obtain ⟨hTangentForward, hTangentBack⟩ := hTangentBorel a
    exact ⟨hAdjointForward, hAdjointBack, hTangentForward, hTangentBack⟩
  have hFlat : S.BoundaryIsFlat → R.BoundaryIsFlat := fun h => h
  exact ⟨R, hF, hN, hAdj, hGeometryR, hPositiveR, hFramed, hFrame, hFlat,
    rfl, rfl, rfl, rfl, rfl, rfl,
    hAtlas, hSurfaceCharts, hSurfaceOrientation, hComplement,
    hNorm, hHerm, hReal, hTower, hTopology, hFiber, hComplex, hVector,
    hDeterminant, hOuter, hInner, hAmbientOrientation,
    hNormalCharts, hSurfaceMetrics, hNormalConnections, hProjection, hAction, hRange,
    actual_reduced_fibers S R hF hRange, hAmbientValue, hReferenceValue, hEtaValue, hMetricValue, hComplementOrientation,
    hHodge, hLocalLift,
    reweighted_source_keeps_its_framed_reduction R hGeometryR hPositiveR hFramed hFrame⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S →
    ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction →
    let G := S.completion
    let A := G.ambientCharts
    let W := Completion.Ambient d
    let P := ASDGeometry.Complement G
    let Z := Model 4
    let outer := Completion.outerEnd d
    let inner := Completion.innerEndMap d
    let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner S.bundle
    let evalAmb {I : Completion.Geometry d} (V : FramedSU2Bundle.{u} d I)
        (C : ASDReference.AmbientConnection V) (s : ∀ p, V.AmbientFiber p)
        (q : W) (v : Z) : V.AmbientFiber q :=
      letI := I.ambientCharts
      C s q v
    let evalRef {I : Completion.Geometry d} (V : FramedSU2Bundle.{u} d I)
        (C : ASDConfiguration.SmoothSU2Connection V) (s : ASDConfiguration.Section V)
        (q : ASDGeometry.Complement I) (v : Z) : V.Fiber q :=
      letI := I.ambientCharts
      C.val.val s q v
    ∃ (R : ASDSetup.Raw.{u} d ν omega)
      (hF : R.bundle.AmbientFiber = S.bundle.AmbientFiber)
      (hN : R.normalReduction.neighborhood = S.normalReduction.neighborhood)
      (hAdj : ASDAdjoint.Fiber R.bundle = ASDAdjoint.Fiber S.bundle),
      let G' := R.completion
      let B := G'.ambientCharts
      let P' := ASDGeometry.Complement G'
      let newBundle := @FramedSU2BundleData.bundle W _ B outer inner R.bundle
      let dAmb := fun p : W =>
        @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) W _ B Z _ _ Z _ (𝓡 4) W _ A id p
      let dComp := fun q : P' =>
        @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
          (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
          (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
      R.GeometryConditions ∧ ASDNormalConventions.PositiveNormalConvention R ∧
      ASDCharacteristicNumbers.ReductionEndCondition R.bundle R.normalReduction ∧
      OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads R ∧ (S.BoundaryIsFlat → R.BoundaryIsFlat) ∧
      R.boundary = S.boundary ∧ R.order = S.order ∧ R.weight = S.weight ∧
      R.delta = S.delta ∧ R.measure = S.measure ∧ R.cutoff = S.cutoff ∧
      B.atlas = A.atlas ∧ G'.surfaceCharts = G.surfaceCharts ∧
      HEq G'.surfaceOrientation G.surfaceOrientation ∧
      G'.complementOpen = G.complementOpen ∧
        HEq (@NativeSU2Bundle.normedFiber W _ B newBundle)
          (@NativeSU2Bundle.normedFiber W _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.hermitianFiber W _ B newBundle)
          (@NativeSU2Bundle.hermitianFiber W _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.realNormedFiber W _ B newBundle)
          (@NativeSU2Bundle.realNormedFiber W _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.scalarTower W _ B newBundle)
          (@NativeSU2Bundle.scalarTower W _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.totalTopology W _ B newBundle)
          (@NativeSU2Bundle.totalTopology W _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.fiberBundle W _ B newBundle)
          (@NativeSU2Bundle.fiberBundle W _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.complexVectorBundle W _ B newBundle)
          (@NativeSU2Bundle.complexVectorBundle W _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.realVectorBundle W _ B newBundle)
          (@NativeSU2Bundle.realVectorBundle W _ A oldBundle) ∧
        HEq (@NativeSU2Bundle.determinant W _ B newBundle)
          (@NativeSU2Bundle.determinant W _ A oldBundle) ∧
        HEq (@FramedSU2BundleData.outer W _ B outer inner R.bundle) (@FramedSU2BundleData.outer W _ A outer inner S.bundle) ∧
        HEq (@FramedSU2BundleData.inner W _ B outer inner R.bundle) (@FramedSU2BundleData.inner W _ A outer inner S.bundle) ∧
      (∀ (p : W) (v : Fin 4 → Z),
        @SmoothOrientation.topForm 4 W _ B G'.ambientOrientation p v =
        @SmoothOrientation.topForm 4 W _ A G.ambientOrientation p (fun i => dAmb p (v i))) ∧
      (∀ s : Completion.Surface d, (R.metricData.normalCharts s).chart =
        (S.metricData.normalCharts s).chart) ∧
      R.metricData.surfaceMetrics = S.metricData.surfaceMetrics ∧
      R.metricData.normalConnections = S.metricData.normalConnections ∧
      (∀ q : R.normalReduction.neighborhood, HEq (R.normalReduction.projection q)
        (S.normalReduction.projection ⟨q.val, Eq.mp
          (congrArg (fun V : TopologicalSpace.Opens W => q.val ∈ V) hN) q.property⟩)) ∧
        (∀ (s : Completion.Surface d) (v : S.bundle.AmbientFiber (Completion.surfaceMap d s)),
          ASDCharacteristicNumbers.surfaceProjection R.bundle R.normalReduction s (cast (congrFun hF.symm (Completion.surfaceMap d s)) v) =
            cast (congrFun hF.symm (Completion.surfaceMap d s)) (ASDCharacteristicNumbers.surfaceProjection S.bundle S.normalReduction s v)) ∧
        (∀ (s : Completion.Surface d) (v : S.bundle.AmbientFiber (Completion.surfaceMap d s)),
          (cast (congrFun hF.symm (Completion.surfaceMap d s)) v ∈
            LinearMap.range (ASDCharacteristicNumbers.surfaceProjection R.bundle R.normalReduction s).toLinearMap) ↔
          v ∈ LinearMap.range (ASDCharacteristicNumbers.surfaceProjection S.bundle S.normalReduction s).toLinearMap) ∧
      (∀ s : Completion.Surface d,
        ∃ e : ASDCharacteristicNumbers.ReducedFiber S.bundle S.normalReduction s ≃ ASDCharacteristicNumbers.ReducedFiber R.bundle R.normalReduction s,
          (∀ v, (e v).val = cast (congrFun hF.symm (Completion.surfaceMap d s)) v.val) ∧
          (∀ w, (e.symm w).val = cast (congrFun hF (Completion.surfaceMap d s)) w.val)) ∧
      (∀ (s : ∀ p, S.bundle.AmbientFiber p) (q : W) (v : Z),
        let s' := fun p => cast (congrFun hF.symm p) (s p)
        HEq (evalAmb R.bundle R.ambientReference s' q v)
          (evalAmb S.bundle S.ambientReference s q (dAmb q v))) ∧
      (∀ (s : ASDConfiguration.Section S.bundle) (q : P') (v : Z),
        let s' : ASDConfiguration.Section R.bundle := fun p => cast (congrFun hF.symm p.val) (s p)
        HEq (evalRef R.bundle R.reference s' q v)
          (evalRef S.bundle S.reference s q (dComp q v))) ∧
      (∀ q : P', R.angularForm q = (S.angularForm q).comp (dComp q)) ∧
      (∀ (q : P') (v w : Z),
        @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') R.metricData.metric q v w =
        @SmoothMetric.tensor 4 P _ (ASDGeometry.complementCharts G) S.metricData.metric q
          (dComp q v) (dComp q w)) ∧
        (∀ (q : P') (v : Fin 4 → Z),
          ASDGeometry.orientationForm G' q v =
            ASDGeometry.orientationForm G q (fun i => dComp q (v i))) ∧
        (∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
          (q : P') (T : ContinuousAlternatingMap ℝ Z F (Fin 2)),
          let H : ContinuousAlternatingMap ℝ Z F (Fin 2) := ASDGeometry.hodgeAt G S.metricData.metric q T
          (ASDGeometry.hodgeAt G' R.metricData.metric q (T.compContinuousLinearMap (dComp q)) :
            ContinuousAlternatingMap ℝ Z F (Fin 2)) = H.compContinuousLinearMap (dComp q)) ∧
      (∀ (s : Completion.Surface d) (T : ASDAdjoint.Section S.bundle),
        ASDAdjoint.localLift R.bundle (R.atlas.charts s)
          (fun q => cast (congrFun hAdj.symm q) (T q)) =
        ASDAdjoint.localLift S.bundle (S.atlas.charts s) T) ∧
        ∀ (δ : Bool → ℝ) (φ : ASDGeometry.Complement R.completion → ℝ),
          let T := EndpointIndexContracts.withWeight R δ φ
          T.GeometryConditions ∧ ASDNormalConventions.PositiveNormalConvention T ∧
          ASDCharacteristicNumbers.ReductionEndCondition T.bundle T.normalReduction ∧
          OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads T ∧ T.Configuration = R.Configuration ∧ T.Solution = R.Solution ∧
          (T.BoundaryIsFlat ↔ R.BoundaryIsFlat) ∧
          (∀ m : ℕ,
            ASDLinearization.SourceSet T.bundle T.adjoint T.atlas T.metricData.metric
              T.measure T.reference T.nativeAdjoint m =
              ASDLinearization.SourceSet R.bundle R.adjoint R.atlas R.metricData.metric
                R.measure R.reference R.nativeAdjoint m ∧
            ASDLinearization.TargetSet T.bundle T.adjoint T.atlas T.metricData.metric
              T.measure T.reference T.nativeAdjoint m =
              ASDLinearization.TargetSet R.bundle R.adjoint R.atlas R.metricData.metric
                R.measure R.reference R.nativeAdjoint m) := the_measured_source_retains_its_actual_oriented_reference.{u}

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredSourceRetainsItsActualOrientedReference
