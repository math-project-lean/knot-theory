import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredCompletionKeepsItsActualPhysicalMetricData
import KnotHolonomy.ProofExecution20261113.OriginalASDSameFramedBundleKeepsBothActualReferenceConnections
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAmbientReferenceKeepsItsActualParallelNormalReduction
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAngularFormKeepsItsActualNormalModel
import KnotHolonomy.ProofExecution20261113.OriginalASDSameOpenReferenceKeepsItsActualBoundaryConnections
import KnotHolonomy.ProofExecution20261113.OriginalASDSameReferencesKeepTheirActualNormalConnectionEquation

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
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRawGeometryKeepsItsActualReferenceData
universe u

/-- The measured completion of the same Raw data carries its reference
connections, the parallel reduction, and the original normal and end laws. -/
theorem the_same_actual_raw_has_a_measured_completion_with_its_original_reference_data :
    ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega),
      S.GeometryConditions →
      let G := S.completion
      let A := G.ambientCharts
      let E := S.bundle
      let W := Completion.Ambient d
      let Z := Model 4
      let P := ASDGeometry.Complement G
      let outer := Completion.outerEnd d
      let inner := Completion.innerEndMap d
      let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner E
      let evalCov {J : Completion.Geometry d} (F : FramedSU2Bundle.{u} d J)
          (C : ASDReference.AmbientConnection F) (s : ∀ p, F.AmbientFiber p)
          (p : W) (z : Z) : F.AmbientFiber p :=
        letI := J.ambientCharts
        C s p z
      let evalComp {J : Completion.Geometry d} (F : FramedSU2Bundle.{u} d J)
          (C : ASDConfiguration.SmoothSU2Connection F) (s : ASDConfiguration.Section F)
          (p : ASDGeometry.Complement J) (z : Z) : F.Fiber p :=
        letI := J.ambientCharts
        C.val.val s p z
      ∃ (G' : Completion.Geometry d) (M' : ASDGeometry.MetricData G')
        (E' : FramedSU2Bundle.{u} d G') (hF : E'.AmbientFiber = E.AmbientFiber)
        (D' : ASDReference.AmbientConnection E') (Aref' : ASDConfiguration.SmoothSU2Connection E')
        (R' : ASDReference.NormalReduction E') (hN : R'.neighborhood = S.normalReduction.neighborhood)
        (eta' : ASDGeometry.Complement G' → Z →L[ℝ] ℝ),
        let B := G'.ambientCharts
        let P' := ASDGeometry.Complement G'
        let newBundle := @FramedSU2BundleData.bundle W _ B outer inner E'
        let dAmb := fun q : W =>
          @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) W _ B Z _ _ Z _ (𝓡 4) W _ A id q
        let dComp := fun q : P' =>
          @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
            (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
            (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
        B.atlas = A.atlas ∧
        G'.surfaceCharts = G.surfaceCharts ∧ HEq G'.surfaceOrientation G.surfaceOrientation ∧
        G'.complementOpen = G.complementOpen ∧
        (∀ s : Completion.Surface d, (M'.normalCharts s).chart = (S.metricData.normalCharts s).chart) ∧
        M'.surfaceMetrics = S.metricData.surfaceMetrics ∧
        M'.normalConnections = S.metricData.normalConnections ∧
        ASDGeometry.MetricConditions G' ν M' ∧
        ASDGeometry.MetricVolumeCondition G' M'.metric S.measure ∧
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
        HEq (@FramedSU2BundleData.outer W _ B outer inner E') (@FramedSU2BundleData.outer W _ A outer inner E) ∧
        HEq (@FramedSU2BundleData.inner W _ B outer inner E') (@FramedSU2BundleData.inner W _ A outer inner E) ∧
        (∀ q : R'.neighborhood,
          HEq (R'.projection q)
            (S.normalReduction.projection ⟨q.val, Eq.mp
              (congrArg (fun U : TopologicalSpace.Opens W => q.val ∈ U) hN) q.property⟩)) ∧
        (letI := B
         letI := G'.ambientManifold
         CovariantDerivative.ContMDiffCovariantDerivative D' ∞) ∧
        ASDReference.AmbientSU2Condition E' D' ∧
        ASDReference.ParallelReduction E' R' D' ∧
        ASDReference.AngularModelCondition E' M' R' S.cutoff eta' ∧
        ASDReference.NormalReferenceEquation E' R' omega eta' D' Aref' ∧
        ASDReference.EndReferenceCondition E' S.boundary Aref' ∧
        (∀ (s : ∀ p, E.AmbientFiber p) (q : W) (z : Z),
          let s' := fun p => cast (congrFun hF.symm p) (s p)
          HEq (evalCov E' D' s' q z) (evalCov E S.ambientReference s q (dAmb q z))) ∧
        (∀ (s : ASDConfiguration.Section E) (q : P') (z : Z),
          let s' : ASDConfiguration.Section E' := fun p => cast (congrFun hF.symm p.val) (s p)
          HEq (evalComp E' Aref' s' q z) (evalComp E S.reference s q (dComp q z))) ∧
        (∀ q : P', eta' q = (S.angularForm q).comp (dComp q)) ∧
        (∀ (q : P') (v w : Z),
          @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') M'.metric q v w =
          @SmoothMetric.tensor 4 P _ (ASDGeometry.complementCharts G) S.metricData.metric q
            (dComp q v) (dComp q w)) ∧
        (∀ (q : P') (v : Fin 4 → Z),
          ASDGeometry.orientationForm G' q v =
            ASDGeometry.orientationForm G q (fun i => dComp q (v i))) ∧
        (∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
          (q : P') (T : ContinuousAlternatingMap ℝ Z F (Fin 2)),
          let H : ContinuousAlternatingMap ℝ Z F (Fin 2) := ASDGeometry.hodgeAt G S.metricData.metric q T
          (ASDGeometry.hodgeAt G' M'.metric q (T.compContinuousLinearMap (dComp q)) :
            ContinuousAlternatingMap ℝ Z F (Fin 2)) = H.compContinuousLinearMap (dComp q)) ∧
        letI := B
        letI := G'.ambientManifold
        let T := TangentSpace (𝓡 4) (M := P')
        let L := Z →L[ℝ] Z
        ∀ a : P',
          @Measurable P' L (borel P') (borel L)
            (fun q => ((trivializationAt Z T q).continuousLinearMapAt ℝ q).comp
              ((trivializationAt Z T a).symmL ℝ q)) ∧
          @Measurable P' L (borel P') (borel L)
            (fun q => ((trivializationAt Z T a).continuousLinearMapAt ℝ q).comp
              ((trivializationAt Z T q).symmL ℝ q)) := by
  intro K d ν omega S hGeometry G A E W Z P outer inner oldBundle evalCov evalComp
  obtain ⟨G', M', hAtlas, hSurface, hSurfaceOrientation, hComplement, hNormalCharts,
    hSurfaceMetrics, hNormalConnections, hMetric, hVolume,
    hMetricTensor, hOrientation, hHodge, hReads⟩ :=
    OriginalASDMeasuredCompletionKeepsItsActualPhysicalMetricData.the_same_measured_completion_keeps_the_original_metric_volume_and_hodge.{u}
      K d ν G S.metricData S.measure hGeometry.metric hGeometry.volume
  obtain ⟨E', hF, D', Aref', hNorm, hHermitian, hReal, hTower, hTotal, hFiberBundle,
    hComplexVector, hRealVector, hDeterminant, hOuter, hInner, hSmooth, hSU2, hAmbient, hOpen⟩ :=
    OriginalASDSameFramedBundleKeepsBothActualReferenceConnections.the_same_framed_su2_bundle_keeps_both_actual_reference_connections
      K d G G' E S.ambientReference S.reference hAtlas hGeometry.ambient_smooth hGeometry.ambient_su2
  obtain ⟨R', hN, hProjection, hParallel⟩ :=
    OriginalASDSameAmbientReferenceKeepsItsActualParallelNormalReduction.the_same_ambient_reference_keeps_the_native_parallel_normal_reduction
      K d G G' E E' S.ambientReference D' hF hAtlas hNorm hHermitian hReal hTower hTotal
      hFiberBundle hRealVector hAmbient S.normalReduction hGeometry.parallelReduction
  obtain ⟨eta', hAngular, hEta⟩ :=
    OriginalASDSameAngularFormKeepsItsActualNormalModel.the_same_angular_form_keeps_its_actual_normal_model
      K d G G' S.metricData M' E E' S.normalReduction R' S.cutoff S.angularForm
      hAtlas hNormalCharts hNormalConnections hN hGeometry.angular
  have hEnds :=
    OriginalASDSameOpenReferenceKeepsItsActualBoundaryConnections.the_same_open_reference_keeps_the_actual_boundary_connections
      K d G G' E E' S.reference Aref' S.boundary hF hAtlas hNorm hHermitian hReal hTower hTotal
      hFiberBundle hRealVector hOuter hInner hOpen hGeometry.ends
  have hNormal :=
    OriginalASDSameReferencesKeepTheirActualNormalConnectionEquation.the_same_actual_references_keep_the_normal_connection_equation
      K d G G' E E' S.ambientReference D' S.reference Aref' S.normalReduction R'
      omega S.angularForm eta' hF hAtlas hNorm hHermitian hReal hTower hTotal hFiberBundle hRealVector
      hAmbient hOpen hEta hN hProjection hGeometry.normalReference
  exact ⟨G', M', E', hF, D', Aref', R', hN, eta',
    hAtlas, hSurface, hSurfaceOrientation, hComplement, hNormalCharts, hSurfaceMetrics,
    hNormalConnections, hMetric, hVolume, hNorm, hHermitian, hReal, hTower, hTotal, hFiberBundle,
    hComplexVector, hRealVector, hDeterminant, hOuter, hInner, hProjection, hSmooth, hSU2,
    hParallel, hAngular, hNormal, hEnds, hAmbient, hOpen, hEta, hMetricTensor, hOrientation,
    hHodge, hReads⟩

#print axioms the_same_actual_raw_has_a_measured_completion_with_its_original_reference_data
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRawGeometryKeepsItsActualReferenceData
