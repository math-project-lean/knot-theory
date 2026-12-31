import KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalDataHasItsMeasuredRawGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDSourceIndexConsumesItsBorelEndSelection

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames

universe u

def ActualSourceFrameReads {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (R : ASDSetup.Raw.{u} d ν omega) : Prop :=
  let G' := R.completion
  let B := G'.ambientCharts
  let P' := ASDGeometry.Complement G'
  let F := ASDAdjoint.AdjointModel
  let Z := Model 4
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
        ((trivializationAt Z T q).symmL ℝ q))

private theorem geometryConditions_withWeight
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (R : ASDSetup.Raw.{u} d ν omega) (δ : Bool → ℝ)
    (φ : ASDGeometry.Complement R.completion → ℝ) :
    (EndpointIndexContracts.withWeight R δ φ).GeometryConditions ↔ R.GeometryConditions := by
  constructor <;> intro h <;>
    exact ⟨h.order_admissible, h.metric, h.volume, h.ambient_smooth, h.ambient_su2,
      h.parallelReduction, h.angular, h.normalReference, h.ends, h.atlasReduction,
      h.coverConnection⟩

set_option linter.unusedVariables false in
theorem the_selected_original_source_uses_its_actual_borel_frames :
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
        ActualSourceFrameReads R ∧
        (S.BoundaryIsFlat → R.BoundaryIsFlat) ∧
        ∀ (δ : Bool → ℝ) (φ : ASDGeometry.Complement R.completion → ℝ),
          let T := EndpointIndexContracts.withWeight R δ φ
          ActualSourceFrameReads T ∧ T.Configuration = R.Configuration ∧ T.Solution = R.Solution ∧
          (T.GeometryConditions ↔ R.GeometryConditions) ∧ (T.BoundaryIsFlat ↔ R.BoundaryIsFlat) ∧
          (∀ m : ℕ,
            ASDLinearization.SourceSet T.bundle T.adjoint T.atlas T.metricData.metric
              T.measure T.reference T.nativeAdjoint m =
              ASDLinearization.SourceSet R.bundle R.adjoint R.atlas R.metricData.metric
                R.measure R.reference R.nativeAdjoint m ∧
            ASDLinearization.TargetSet T.bundle T.adjoint T.atlas T.metricData.metric
              T.measure T.reference T.nativeAdjoint m =
              ASDLinearization.TargetSet R.bundle R.adjoint R.atlas R.metricData.metric
                R.measure R.reference R.nativeAdjoint m) := by
  intro K d ν omega S hGeometry hNormal G A W P Z evalAmb evalRef
  obtain ⟨R, hF, hN, hAdj, hGeometryR, hNormalR, hBoundary, hOrder, hWeight, hDelta, hMeasure,
    hCutoff, hAtlas, hSurfaceCharts, hSurfaceOrientation, hAmbientOrientation, hNormalCharts,
    hSurfaceMetrics, hNormalConnections, hProjection, hAmbientReference, hReference,
    hAngular, hMetric, hLocalLift, hReads⟩ :=
    OriginalASDSamePhysicalDataHasItsMeasuredRawGeometry.the_same_physical_data_has_its_measured_raw_geometry
      S hGeometry hNormal
  have hFrame : ActualSourceFrameReads R := hReads
  refine ⟨R, hF, hN, hAdj, hGeometryR, hNormalR, hBoundary, hOrder, hWeight, hDelta, hMeasure,
    hCutoff, hAtlas, hSurfaceCharts, hSurfaceOrientation, hAmbientOrientation, hNormalCharts,
    hSurfaceMetrics, hNormalConnections, hProjection, hAmbientReference, hReference,
    hAngular, hMetric, hLocalLift, hFrame, ?_, ?_⟩
  · intro hFlat
    unfold ASDSetup.Raw.BoundaryIsFlat at hFlat ⊢
    rw [hBoundary]
    exact hFlat
  · intro δ φ
    let T := EndpointIndexContracts.withWeight R δ φ
    have hFrameT : ActualSourceFrameReads T := hFrame
    exact ⟨hFrameT, rfl, rfl, geometryConditions_withWeight R δ φ, Iff.rfl,
      fun _ => ⟨rfl, rfl⟩⟩

#print axioms the_selected_original_source_uses_its_actual_borel_frames

end KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
