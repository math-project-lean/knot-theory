import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRawGeometryKeepsItsActualReferenceData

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredSurfaceKeepsItsActualFramedReduction

universe u

private theorem same_frame_base {M : Type} [TopologicalSpace M] {V V' : M → Type u}
    (hV : V' = V) (t : TopologicalSpace (TotalSpace SU2Model V))
    (t' : TopologicalSpace (TotalSpace SU2Model V')) (hT : HEq t' t)
    (e : letI := t; Trivialization SU2Model (π SU2Model V))
    (e' : letI := t'; Trivialization SU2Model (π SU2Model V'))
    (hFrame : HEq e' e) (q : M) :
    (letI := t; q ∈ e.baseSet) → (letI := t'; q ∈ e'.baseSet) := by
  cases hV
  cases hT
  cases hFrame
  exact id

private theorem same_inverse_frame {M : Type} [TopologicalSpace M] {V V' : M → Type u}
    (hV : V' = V)
    (n : ∀ p, NormedAddCommGroup (V p)) (n' : ∀ p, NormedAddCommGroup (V' p))
    (hn : HEq n' n)
    (t : TopologicalSpace (TotalSpace SU2Model V))
    (t' : TopologicalSpace (TotalSpace SU2Model V')) (hT : HEq t' t)
    (e : letI := t; Trivialization SU2Model (π SU2Model V))
    (e' : letI := t'; Trivialization SU2Model (π SU2Model V'))
    (hFrame : HEq e' e) (q : M) (v : SU2Model) :
    HEq (letI := t'; letI := n'; e'.symm q v)
      (letI := t; letI := n; e.symm q v) := by
  cases hV
  cases hn
  cases hT
  cases hFrame
  rfl

private theorem same_projection_value {M : Type} {V V' : M → Type u}
    (hV : V' = V)
    (n : ∀ p, NormedAddCommGroup (V p)) (n' : ∀ p, NormedAddCommGroup (V' p))
    (hn : HEq n' n)
    (h : letI := n; ∀ p, InnerProductSpace ℂ (V p))
    (h' : letI := n'; ∀ p, InnerProductSpace ℂ (V' p))
    (hh : HEq h' h) (q : M)
    (P : letI := n; letI := h; V q →L[ℂ] V q)
    (P' : letI := n'; letI := h'; V' q →L[ℂ] V' q)
    (hP : HEq P' P) {x : V q} {x' : V' q} (hx : HEq x' x) :
    HEq (letI := n'; letI := h'; P' x') (letI := n; letI := h; P x) := by
  cases hV
  cases hn
  cases hh
  cases hP
  cases hx
  rfl

private theorem surface_projection_transport
    {K : Representative} {d : ImmersedDisk K} (G G' : Completion.Geometry d)
    (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
    (R : ASDReference.NormalReduction E) (R' : ASDReference.NormalReduction E')
    (hF : E'.AmbientFiber = E.AmbientFiber) (hN : R'.neighborhood = R.neighborhood) :
    let W := Completion.Ambient d
    let A := G.ambientCharts
    let B := G'.ambientCharts
    let outer := Completion.outerEnd d
    let inner := Completion.innerEndMap d
    let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner E
    let newBundle := @FramedSU2BundleData.bundle W _ B outer inner E'
    HEq (@NativeSU2Bundle.normedFiber W _ B newBundle)
      (@NativeSU2Bundle.normedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.hermitianFiber W _ B newBundle)
      (@NativeSU2Bundle.hermitianFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.totalTopology W _ B newBundle)
      (@NativeSU2Bundle.totalTopology W _ A oldBundle) →
    HEq (@FramedSU2BundleData.outer W _ B outer inner E') (@FramedSU2BundleData.outer W _ A outer inner E) →
    HEq (@FramedSU2BundleData.inner W _ B outer inner E') (@FramedSU2BundleData.inner W _ A outer inner E) →
    (∀ q : R'.neighborhood,
      HEq (R'.projection q)
        (R.projection ⟨q.val, Eq.mp
          (congrArg (fun U : TopologicalSpace.Opens W => q.val ∈ U) hN) q.property⟩)) →
    ASDCharacteristicNumbers.ReductionEndCondition E R →
    (∀ (s : Completion.Surface d) (v : E.AmbientFiber (Completion.surfaceMap d s)),
      ASDCharacteristicNumbers.surfaceProjection E' R' s (cast (congrFun hF.symm (Completion.surfaceMap d s)) v) =
        cast (congrFun hF.symm (Completion.surfaceMap d s)) (ASDCharacteristicNumbers.surfaceProjection E R s v)) ∧
    (∀ (s : Completion.Surface d) (v : E.AmbientFiber (Completion.surfaceMap d s)),
      (cast (congrFun hF.symm (Completion.surfaceMap d s)) v ∈
        LinearMap.range (ASDCharacteristicNumbers.surfaceProjection E' R' s).toLinearMap) ↔
      v ∈ LinearMap.range (ASDCharacteristicNumbers.surfaceProjection E R s).toLinearMap) ∧
    ASDCharacteristicNumbers.ReductionEndCondition E' R' := by
  intro W A B outer inner oldBundle newBundle hNorm hHermitian hTotal hOuter hInner
    hProjection hEnds
  have hSurface (s : Completion.Surface d) :
      HEq (ASDCharacteristicNumbers.surfaceProjection E' R' s) (ASDCharacteristicNumbers.surfaceProjection E R s) :=
    hProjection ⟨Completion.surfaceMap d s, R'.contains_surface (Set.mem_range_self s)⟩
  have hApply (s : Completion.Surface d)
      {x : E.AmbientFiber (Completion.surfaceMap d s)}
      {x' : E'.AmbientFiber (Completion.surfaceMap d s)} (hx : HEq x' x) :
      HEq (ASDCharacteristicNumbers.surfaceProjection E' R' s x') (ASDCharacteristicNumbers.surfaceProjection E R s x) :=
    same_projection_value hF
      (@NativeSU2Bundle.normedFiber W _ A oldBundle)
      (@NativeSU2Bundle.normedFiber W _ B newBundle) hNorm
      (@NativeSU2Bundle.hermitianFiber W _ A oldBundle)
      (@NativeSU2Bundle.hermitianFiber W _ B newBundle) hHermitian
      (Completion.surfaceMap d s) (ASDCharacteristicNumbers.surfaceProjection E R s) (ASDCharacteristicNumbers.surfaceProjection E' R' s)
      (hSurface s) hx
  have hCast (s : Completion.Surface d) (v : E.AmbientFiber (Completion.surfaceMap d s)) :
      ASDCharacteristicNumbers.surfaceProjection E' R' s (cast (congrFun hF.symm (Completion.surfaceMap d s)) v) =
        cast (congrFun hF.symm (Completion.surfaceMap d s)) (ASDCharacteristicNumbers.surfaceProjection E R s v) :=
    eq_of_heq ((hApply s (cast_heq (congrFun hF.symm (Completion.surfaceMap d s)) v)).trans
      (cast_heq (congrFun hF.symm (Completion.surfaceMap d s)) (ASDCharacteristicNumbers.surfaceProjection E R s v)).symm)
  refine ⟨hCast, ?_, ?_, ?_⟩
  · intro s v
    constructor
    · rintro ⟨w, hw⟩
      let e := congrFun hF.symm (Completion.surfaceMap d s)
      let x := cast e.symm w
      have hx : cast e x = w :=
        eq_of_heq ((cast_heq e x).trans (cast_heq e.symm w))
      refine ⟨x, ?_⟩
      have he : cast e (ASDCharacteristicNumbers.surfaceProjection E R s x) = cast e v := by
        exact (hCast s x).symm.trans ((congrArg (ASDCharacteristicNumbers.surfaceProjection E' R' s) hx).trans hw)
      exact eq_of_heq (((cast_heq e (ASDCharacteristicNumbers.surfaceProjection E R s x)).symm.trans
        (heq_of_eq he)).trans (cast_heq e v))
    · rintro ⟨w, hw⟩
      refine ⟨cast (congrFun hF.symm (Completion.surfaceMap d s)) w, ?_⟩
      exact (hCast s w).trans (congrArg (cast (congrFun hF.symm (Completion.surfaceMap d s))) hw)
  · intro p
    let s := Completion.outerSurfaceEnd d p
    let q := Completion.surfaceMap d s
    obtain ⟨hBase, hLine⟩ := hEnds.1 p
    have hBase' := same_frame_base hF
      (@NativeSU2Bundle.totalTopology W _ A oldBundle)
      (@NativeSU2Bundle.totalTopology W _ B newBundle) hTotal
      (@FramedSU2BundleData.outer W _ A outer inner E)
      (@FramedSU2BundleData.outer W _ B outer inner E') hOuter q hBase
    have hFrame (v : SU2Model) :
        HEq (letI := G'.ambientCharts; E'.outer.symmL ℂ q v)
          (letI := G.ambientCharts; E.outer.symmL ℂ q v) := by
      have hNew := (letI := G'.ambientCharts; E'.outer.symmL_apply (R := ℂ) hBase' v)
      have hOld := (letI := G.ambientCharts; E.outer.symmL_apply (R := ℂ) hBase v)
      have hInverse := same_inverse_frame hF
        (@NativeSU2Bundle.normedFiber W _ A oldBundle)
        (@NativeSU2Bundle.normedFiber W _ B newBundle) hNorm
        (@NativeSU2Bundle.totalTopology W _ A oldBundle)
        (@NativeSU2Bundle.totalTopology W _ B newBundle) hTotal
        (@FramedSU2BundleData.outer W _ A outer inner E)
        (@FramedSU2BundleData.outer W _ B outer inner E') hOuter q v
      exact ((heq_of_eq hNew).trans hInverse).trans (heq_of_eq hOld.symm)
    refine ⟨hBase', ?_⟩
    intro v
    exact eq_of_heq (((hApply s (hFrame v)).trans (heq_of_eq (hLine v))).trans
      (hFrame ((v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0)).symm)
  · intro p
    let s := Completion.innerSurfaceEnd d p
    let q := Completion.surfaceMap d s
    obtain ⟨hBase, hLine⟩ := hEnds.2 p
    have hBase' := same_frame_base hF
      (@NativeSU2Bundle.totalTopology W _ A oldBundle)
      (@NativeSU2Bundle.totalTopology W _ B newBundle) hTotal
      (@FramedSU2BundleData.inner W _ A outer inner E)
      (@FramedSU2BundleData.inner W _ B outer inner E') hInner q hBase
    have hFrame (v : SU2Model) :
        HEq (letI := G'.ambientCharts; E'.inner.symmL ℂ q v)
          (letI := G.ambientCharts; E.inner.symmL ℂ q v) := by
      have hNew := (letI := G'.ambientCharts; E'.inner.symmL_apply (R := ℂ) hBase' v)
      have hOld := (letI := G.ambientCharts; E.inner.symmL_apply (R := ℂ) hBase v)
      have hInverse := same_inverse_frame hF
        (@NativeSU2Bundle.normedFiber W _ A oldBundle)
        (@NativeSU2Bundle.normedFiber W _ B newBundle) hNorm
        (@NativeSU2Bundle.totalTopology W _ A oldBundle)
        (@NativeSU2Bundle.totalTopology W _ B newBundle) hTotal
        (@FramedSU2BundleData.inner W _ A outer inner E)
        (@FramedSU2BundleData.inner W _ B outer inner E') hInner q v
      exact ((heq_of_eq hNew).trans hInverse).trans (heq_of_eq hOld.symm)
    refine ⟨hBase', ?_⟩
    intro v
    exact eq_of_heq (((hApply s (hFrame v)).trans (heq_of_eq (hLine v))).trans
      (hFrame ((v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0)).symm)

theorem the_measured_surface_keeps_its_actual_framed_reduction :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega),
      S.GeometryConditions → ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction →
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
        (∀ (s : Completion.Surface d) (v : E.AmbientFiber (Completion.surfaceMap d s)),
          ASDCharacteristicNumbers.surfaceProjection E' R' s (cast (congrFun hF.symm (Completion.surfaceMap d s)) v) =
            cast (congrFun hF.symm (Completion.surfaceMap d s)) (ASDCharacteristicNumbers.surfaceProjection E S.normalReduction s v)) ∧
        (∀ (s : Completion.Surface d) (v : E.AmbientFiber (Completion.surfaceMap d s)),
          (cast (congrFun hF.symm (Completion.surfaceMap d s)) v ∈
            LinearMap.range (ASDCharacteristicNumbers.surfaceProjection E' R' s).toLinearMap) ↔
          v ∈ LinearMap.range (ASDCharacteristicNumbers.surfaceProjection E S.normalReduction s).toLinearMap) ∧
        ASDCharacteristicNumbers.ReductionEndCondition E' R' ∧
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
  intro K d ν omega S hGeometry hEnds G A E W Z P outer inner oldBundle evalCov evalComp
  obtain ⟨G', M', E', hF, D', Aref', R', hN, eta',
    hAtlas, hSurface, hSurfaceOrientation, hComplement, hNormalCharts, hSurfaceMetrics,
    hNormalConnections, hMetric, hVolume, hNorm, hHermitian, hReal, hTower, hTotal, hFiberBundle,
    hComplexVector, hRealVector, hDeterminant, hOuter, hInner, hProjection, hSmooth, hSU2,
    hParallel, hAngular, hNormal, hReferenceEnds, hAmbient, hOpen, hEta, hMetricTensor, hOrientation,
    hHodge, hReads⟩ :=
    OriginalASDMeasuredRawGeometryKeepsItsActualReferenceData.the_same_actual_raw_has_a_measured_completion_with_its_original_reference_data
      S hGeometry
  obtain ⟨hAction, hRange, hFramed⟩ :=
    surface_projection_transport G G' E E' S.normalReduction R' hF hN
      hNorm hHermitian hTotal hOuter hInner hProjection hEnds
  exact ⟨G', M', E', hF, D', Aref', R', hN, eta',
    hAtlas, hSurface, hSurfaceOrientation, hComplement, hNormalCharts, hSurfaceMetrics,
    hNormalConnections, hMetric, hVolume, hNorm, hHermitian, hReal, hTower, hTotal, hFiberBundle,
    hComplexVector, hRealVector, hDeterminant, hOuter, hInner, hProjection,
    hAction, hRange, hFramed, hSmooth, hSU2,
    hParallel, hAngular, hNormal, hReferenceEnds, hAmbient, hOpen, hEta, hMetricTensor, hOrientation,
    hHodge, hReads⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega),
      S.GeometryConditions → ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction →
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
        (∀ (s : Completion.Surface d) (v : E.AmbientFiber (Completion.surfaceMap d s)),
          ASDCharacteristicNumbers.surfaceProjection E' R' s (cast (congrFun hF.symm (Completion.surfaceMap d s)) v) =
            cast (congrFun hF.symm (Completion.surfaceMap d s)) (ASDCharacteristicNumbers.surfaceProjection E S.normalReduction s v)) ∧
        (∀ (s : Completion.Surface d) (v : E.AmbientFiber (Completion.surfaceMap d s)),
          (cast (congrFun hF.symm (Completion.surfaceMap d s)) v ∈
            LinearMap.range (ASDCharacteristicNumbers.surfaceProjection E' R' s).toLinearMap) ↔
          v ∈ LinearMap.range (ASDCharacteristicNumbers.surfaceProjection E S.normalReduction s).toLinearMap) ∧
        ASDCharacteristicNumbers.ReductionEndCondition E' R' ∧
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
              ((trivializationAt Z T q).symmL ℝ q)) := the_measured_surface_keeps_its_actual_framed_reduction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredSurfaceKeepsItsActualFramedReduction
