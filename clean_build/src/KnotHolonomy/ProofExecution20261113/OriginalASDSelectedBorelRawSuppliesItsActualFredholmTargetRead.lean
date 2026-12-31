import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedBorelRawHasItsExactNativeLowTarget

noncomputable section
open Bundle Manifold MeasureTheory Set
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open scoped _root_.Topology Manifold ContDiff InnerProductSpace ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSelectedBorelRawSuppliesItsActualFredholmTargetRead
universe u

def ExpectedOriginalASDSelectedBorelRawSuppliesItsActualFredholmTargetRead : Prop :=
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
        let _F := ASDAdjoint.AdjointModel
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
        OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads R ∧
        (S.BoundaryIsFlat → R.BoundaryIsFlat) ∧
        ∀ (δ : Bool → ℝ) (φ : ASDGeometry.Complement R.completion → ℝ),
          let T := EndpointIndexContracts.withWeight R δ φ
          OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads T ∧ T.Configuration = R.Configuration ∧ T.Solution = R.Solution ∧
          (T.GeometryConditions ↔ R.GeometryConditions) ∧ (T.BoundaryIsFlat ↔ R.BoundaryIsFlat) ∧
          (∀ m : ℕ,
            ASDLinearization.SourceSet T.bundle T.adjoint T.atlas T.metricData.metric
              T.measure T.reference T.nativeAdjoint m =
              ASDLinearization.SourceSet R.bundle R.adjoint R.atlas R.metricData.metric
                R.measure R.reference R.nativeAdjoint m ∧
            ASDLinearization.TargetSet T.bundle T.adjoint T.atlas T.metricData.metric
              T.measure T.reference T.nativeAdjoint m =
              ASDLinearization.TargetSet R.bundle R.adjoint R.atlas R.metricData.metric
                R.measure R.reference R.nativeAdjoint m) ∧
          let G₁ := T.completion
          let P₁ := ASDGeometry.Complement G₁
          letI := G₁.ambientCharts
          letI := G₁.ambientManifold
          letI := T.adjoint.fiberBundle
          letI := T.adjoint.vectorBundle
          letI := T.adjoint.smoothBundle
          letI : MeasurableSpace P₁ := borel P₁
          let μ := T.measure
          let f := fun q : P₁ => ASDGeometry.orientationForm G₁ q (ASDGeometry.tangentFrame G₁ q)
          let sign := fun q : P₁ => if 0 < f q then (1 : ℝ) else -1
          let H := EuclideanSpace ℝ (Fin 12)
          let b := EuclideanSpace.basisFun (Fin 12) ℝ
          let N := Lp NativeTargetValue 2 μ
          let Y := Lp H 2 μ
          let TYamb := ASDLinearization.TargetSpace μ 1
          let TYexact := ASDLinearization.TargetSet T.bundle T.adjoint T.atlas T.metricData.metric μ T.reference T.nativeAdjoint 1
          Measurable sign ∧
          ∃ frame : P₁ → H →ₗᵢ[ℝ] NativeTargetValue,
            (∀ q, Set.range (frame q) = (nativeTargetValues T q : Set NativeTargetValue)) ∧
            (∀ q q', sign q = sign q' → frame q = frame q') ∧
            (∀ v : H, Measurable (fun q => frame q v)) ∧
            let adj := fun q (w : NativeTargetValue) =>
              (WithLp.toLp 2 (fun i : Fin 12 => inner ℝ (frame q (b i)) w) : H)
            ∃ Y₀ : Submodule ℝ N,
              (∀ z : N, z ∈ Y₀ ↔ ∀ᵐ q ∂μ, z q ∈ nativeTargetValues T q) ∧
              IsClosed (Y₀ : Set N) ∧ CompleteSpace Y₀ ∧
              ∃ IY₀ : Y ≃ₗᵢ[ℝ] Y₀,
                (∀ v : Y, (fun q => (IY₀ v : N) q) =ᵐ[μ] fun q => frame q (v q)) ∧
                (∀ z : Y₀, (fun q => IY₀.symm z q) =ᵐ[μ] fun q => adj q ((z : N) q)) ∧
                ∃ pack : TYamb ≃ₗᵢ[ℝ] N,
                  (∀ y : TYamb, (fun q => pack y q) =ᵐ[μ]
                    fun q => WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q)) ∧
                  IsClosed (pack '' TYexact) ∧
                  (Y₀ : Set N) = pack '' TYexact ∧
                  (∃ TY : Submodule ℝ TYamb, (TY : Set TYamb) = TYexact) ∧
                  ∀ TY : Submodule ℝ TYamb, (TY : Set TYamb) = TYexact →
                    ∃ read : TY →ₗᵢ[ℝ] Y₀,
                      (∀ y : TY, (read y : N) = pack y.val) ∧ IsClosed (Set.range read) ∧
                      (Function.Surjective read ↔ (Y₀ : Set N) ⊆ pack '' TYexact) ∧
                      Function.Surjective read ∧
                      ∃ IY : Y₀ ≃ₗᵢ[ℝ] TY,
                        (∀ z : Y₀, pack ((IY z : TY) : TYamb) = (z : N)) ∧
                        (∀ y : TY, IY.symm y = read y) ∧
                        ∃ IYgraph : Y ≃L[ℝ] TY,
                          IYgraph = (IY₀.trans IY).toContinuousLinearEquiv ∧
                          (∀ v : Y, (fun q => WithLp.toLp 2
                            ((WithLp.ofLp (IYgraph v : TYamb)).1 0 q,
                             (WithLp.ofLp (IYgraph v : TYamb)).2 0 q)) =ᵐ[μ]
                            fun q => frame q (v q)) ∧
                          (∀ y : TY, (fun q => IYgraph.symm y q) =ᵐ[μ]
                            fun q => adj q (pack y.val q))


theorem the_actual_selected_borel_raw_supplies_its_actual_fredholm_target_read :
    ExpectedOriginalASDSelectedBorelRawSuppliesItsActualFredholmTargetRead.{u} := by
  intro K d ν omega S hGeometry hNormal
  obtain ⟨R, hF, hN, hAdj, hGeometryR, hNormalR, hBoundary, hOrder, hWeight, hDelta,
    hMeasure, hCutoff, hAtlas, hSurfaceCharts, hSurfaceOrientation, hAmbientOrientation,
    hNormalCharts, hSurfaceMetrics, hNormalConnections, hNormalProjection, hAmbientRef,
    hReference, hAngular, hMetric, hLift, hSourceR, hBoundaryFlat, hWeights⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDSelectedBorelRawHasItsExactNativeLowTarget.the_actual_selected_borel_raw_has_its_exact_native_low_target S hGeometry hNormal
  refine ⟨R, hF, hN, hAdj, hGeometryR, hNormalR, hBoundary, hOrder, hWeight, hDelta,
    hMeasure, hCutoff, hAtlas, hSurfaceCharts, hSurfaceOrientation, hAmbientOrientation,
    hNormalCharts, hSurfaceMetrics, hNormalConnections, hNormalProjection, hAmbientRef,
    hReference, hAngular, hMetric, hLift, hSourceR, hBoundaryFlat, ?_⟩
  intro δ φ
  obtain ⟨hSourceT, hConfiguration, hSolution, hGeometryT, hFlatT, hSets, hTarget⟩ :=
    hWeights δ φ
  refine ⟨hSourceT, hConfiguration, hSolution, hGeometryT, hFlatT, hSets, ?_⟩
  obtain ⟨hSign, frame, hRange, hBySign, hFrameMeasurable, Y₀, hNative, hClosed, hComplete,
    IY₀, hForward, hBackward, pack, hPack, hImageClosed, hImage, hExistsTY, hReadTY⟩ := hTarget
  refine ⟨hSign, frame, hRange, hBySign, hFrameMeasurable, Y₀, hNative, hClosed, hComplete,
    IY₀, hForward, hBackward, pack, hPack, hImageClosed, hImage, hExistsTY, ?_⟩
  intro TY hTY
  obtain ⟨read, hReadEq, hReadClosed, hSurjIff, hSurj, IY, hInversePack, hInverseRead⟩ :=
    hReadTY TY hTY
  refine ⟨read, hReadEq, hReadClosed, hSurjIff, hSurj, IY, hInversePack, hInverseRead,
    (IY₀.trans IY).toContinuousLinearEquiv, rfl, ?_, ?_⟩
  · intro v
    have hReadForward := hPack (IY (IY₀ v)).val
    rw [hInversePack (IY₀ v)] at hReadForward
    exact hReadForward.symm.trans (hForward v)
  · intro y
    change (fun q => IY₀.symm (IY.symm y) q) =ᵐ[_] _
    rw [hInverseRead y]
    have hReadBackward := hBackward (read y)
    rw [hReadEq y] at hReadBackward
    exact hReadBackward

end KnotHolonomy.ProofExecution20261113.OriginalASDSelectedBorelRawSuppliesItsActualFredholmTargetRead
