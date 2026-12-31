import KnotHolonomy.ProofExecution20261113.Original0306Assumption
import KnotHolonomy.ProofExecution20261113.EndGeometryConstruction
import KnotHolonomy.ProofExecution20261113.NativeEndConnectionConstruction
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRawGeometryKeepsItsActualReferenceData
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRawHasItsActualOrbifoldAdjointData
import KnotHolonomy.ProofExecution20261113.OriginalASDComplementOrientationFixesItsActualAmbientOrientation
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalNormalsKeepTheirPositiveConvention

noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalDataHasItsMeasuredRawGeometry
universe u

theorem the_same_physical_data_has_its_measured_raw_geometry :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S →
    let G := S.completion
    let A := G.ambientCharts
    let W := Completion.Ambient d
    let P := ASDGeometry.Complement G
    let Z := Model 4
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
      let F := ASDAdjoint.AdjointModel
      let dAmb := fun p : W =>
        @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) W _ B Z _ _ Z _ (𝓡 4) W _ A id p
      let dComp := fun q : P' =>
        @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
          (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
          (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
      R.GeometryConditions ∧ ASDNormalConventions.PositiveNormalConvention R ∧
      R.boundary = S.boundary ∧ R.order = S.order ∧ R.weight = S.weight ∧
      R.delta = S.delta ∧ R.measure = S.measure ∧ R.cutoff = S.cutoff ∧
      B.atlas = A.atlas ∧ G'.surfaceCharts = G.surfaceCharts ∧
      HEq G'.surfaceOrientation G.surfaceOrientation ∧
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
      (∀ (s : Completion.Surface d) (T : ASDAdjoint.Section S.bundle),
        ASDAdjoint.localLift R.bundle (R.atlas.charts s)
          (fun q => cast (congrFun hAdj.symm q) (T q)) =
        ASDAdjoint.localLift S.bundle (S.atlas.charts s) T) ∧
      letI := B
      letI := G'.ambientManifold
      letI := R.adjoint.fiberBundle
      letI := R.adjoint.vectorBundle
      let T := TangentSpace (𝓡 4) (M := P')
      let V := ASDAdjoint.Fiber R.bundle
      let L := Z →L[ℝ] Z
      let M := F →L[ℝ] F
      ∀ a : P',
        @Measurable P' M (borel P') (borel M)
          (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F V a).symmL ℝ q)) ∧
        @Measurable P' M (borel P') (borel M)
          (fun q => ((trivializationAt F V a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F V q).symmL ℝ q)) ∧
        @Measurable P' L (borel P') (borel L)
          (fun q => ((trivializationAt Z T q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Z T a).symmL ℝ q)) ∧
        @Measurable P' L (borel P') (borel L)
          (fun q => ((trivializationAt Z T a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Z T q).symmL ℝ q)) := by
  intro K d ν omega S hGeometry hPositive G A W P Z evalAmb evalRef
  obtain ⟨G', M', E', hF, D', Aref', N', hN, eta',
    hAtlas, hSurfaceCharts, hSurfaceOrientation, _, hNormalCharts, hSurfaceMetrics, hNormalConnections,
    hMetric, hVolume, hNorm, hHerm, hReal, hTower, hTopology, hFiber, hComplex, hVector, _, _, _,
    hProjection, hAmbientSmooth, hSU2, hParallel, hAngular, hNormalReference, hEndReference,
    hAmbientValue, hReferenceValue, hEtaValue, hMetricValue, hComplementOrientation, _, hTangentBorel⟩ :=
    OriginalASDMeasuredRawGeometryKeepsItsActualReferenceData.the_same_actual_raw_has_a_measured_completion_with_its_original_reference_data
      S hGeometry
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
  refine ⟨R, hF, hN, hAdj, hGeometryR, hPositiveR, rfl, rfl, rfl, rfl, rfl, rfl,
    hAtlas, hSurfaceCharts, hSurfaceOrientation, hAmbientOrientation, hNormalCharts, hSurfaceMetrics,
    hNormalConnections, hProjection, hAmbientValue, hReferenceValue, hEtaValue, hMetricValue,
    hLocalLift, ?_⟩
  refine fun a => ?_
  obtain ⟨hAdjointForward, hAdjointBack⟩ := hAdjointBorel a
  obtain ⟨hTangentForward, hTangentBack⟩ := hTangentBorel a
  exact ⟨hAdjointForward, hAdjointBack, hTangentForward, hTangentBack⟩

#print axioms the_same_physical_data_has_its_measured_raw_geometry
end KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalDataHasItsMeasuredRawGeometry
