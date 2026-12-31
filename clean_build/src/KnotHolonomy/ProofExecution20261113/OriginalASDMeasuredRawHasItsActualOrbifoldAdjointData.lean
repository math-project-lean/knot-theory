import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
import KnotHolonomy.ProofExecution20261113.OriginalAdjointGeometryHasActualBorelPreferredFrames
import KnotHolonomy.ProofExecution20261113.OriginalASDSameOrbifoldAtlasKeepsItsActualNormalReduction
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalAdjointBundleKeepsItsSmoothSections
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalAdjointReferenceKeepsItsNativeDerivative
import KnotHolonomy.ProofExecution20261113.OriginalASDSameOrbifoldChartKeepsItsActualCoverConnection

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
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRawHasItsActualOrbifoldAdjointData
universe u

theorem the_same_measured_raw_keeps_its_actual_orbifold_adjoint_data :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    S.GeometryConditions →
    let G := S.completion
    let E := S.bundle
    ∀ (G' : Completion.Geometry d) (E' : FramedSU2Bundle.{u} d G')
      (M' : ASDGeometry.MetricData G') (R' : ASDReference.NormalReduction E')
      (Aref' : ASDConfiguration.SmoothSU2Connection E')
      (hF : E'.AmbientFiber = E.AmbientFiber),
    let W := Completion.Ambient d
    let A := G.ambientCharts
    let B := G'.ambientCharts
    let outer := Completion.outerEnd d
    let inner := Completion.innerEndMap d
    let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner E
    let newBundle := @FramedSU2BundleData.bundle W _ B outer inner E'
    let P := ASDGeometry.Complement G
    let P' := ASDGeometry.Complement G'
    let Z := Model 4
    let dComp := fun q : P' =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
        (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
        (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
    let transportS := fun (s : ASDAdjoint.OriginalSection E) (q : P') =>
      cast (congrFun hF.symm q.val) (s q)
    let referenceValue {I : Completion.Geometry d} (V : FramedSU2Bundle.{u} d I)
        (C : ASDConfiguration.SmoothSU2Connection V) (s : ASDConfiguration.Section V)
        (q : ASDGeometry.Complement I) (v : Z) : V.Fiber q :=
      letI := I.ambientCharts
      C.val.val s q v
    let value {I : Completion.Geometry d} (V : FramedSU2Bundle.{u} d I)
        (J0 : ASDAdjoint.Geometry V) (A0 : ASDConfiguration.SmoothSU2Connection V)
        (D0 : ASDAdjoint.NativeAdjointConnection V J0 A0.val.val)
        (T : ASDAdjoint.Section V) (q : ASDGeometry.Complement I) (v : Z) : ASDAdjoint.Fiber V q :=
      letI := I.ambientCharts
      letI := I.ambientManifold
      letI := J0.fiberBundle
      letI := J0.vectorBundle
      letI := J0.smoothBundle
      D0.val T q v
    B.atlas = A.atlas →
    HEq (@NativeSU2Bundle.normedFiber W _ B newBundle)
      (@NativeSU2Bundle.normedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.hermitianFiber W _ B newBundle)
      (@NativeSU2Bundle.hermitianFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.realNormedFiber W _ B newBundle)
      (@NativeSU2Bundle.realNormedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.scalarTower W _ B newBundle)
      (@NativeSU2Bundle.scalarTower W _ A oldBundle) →
    HEq (@NativeSU2Bundle.totalTopology W _ B newBundle)
      (@NativeSU2Bundle.totalTopology W _ A oldBundle) →
    HEq (@NativeSU2Bundle.fiberBundle W _ B newBundle)
      (@NativeSU2Bundle.fiberBundle W _ A oldBundle) →
    HEq (@NativeSU2Bundle.complexVectorBundle W _ B newBundle)
      (@NativeSU2Bundle.complexVectorBundle W _ A oldBundle) →
    HEq (@NativeSU2Bundle.realVectorBundle W _ B newBundle)
      (@NativeSU2Bundle.realVectorBundle W _ A oldBundle) →
    (∀ s : Completion.Surface d, (M'.normalCharts s).chart = (S.metricData.normalCharts s).chart) →
    ∀ (hN : R'.neighborhood = S.normalReduction.neighborhood),
    (∀ q : R'.neighborhood, HEq (R'.projection q)
      (S.normalReduction.projection ⟨q.val, Eq.mp
        (congrArg (fun V : TopologicalSpace.Opens W => q.val ∈ V) hN) q.property⟩)) →
    (∀ (s : ASDAdjoint.OriginalSection E) (q : P') (v : Z),
      HEq (referenceValue E' Aref' (transportS s) q v)
        (referenceValue E S.reference s q (dComp q v))) →
    ∃ (J' : ASDAdjoint.Geometry E') (L' : ASDAdjoint.OrbifoldAtlas E' ν omega)
      (hAdj : ASDAdjoint.Fiber E' = ASDAdjoint.Fiber E),
      let transport := fun (T : ASDAdjoint.Section E) (q : P') =>
        cast (congrFun hAdj.symm q) (T q)
      let D' := NativeAdjointConnectionConstruction.nativeAdjointConnection E' J' Aref'
      let F := ASDAdjoint.AdjointModel
      let V := ASDAdjoint.Fiber E'
      ASDReference.AtlasReductionCondition E' M' R' L' ∧
      (∀ s : Completion.Surface d, (L'.charts s).chart = M'.normalCharts s ∧
        (L'.charts s).ell = (S.atlas.charts s).ell ∧
        HEq (L'.charts s).fiberIsometry (S.atlas.charts s).fiberIsometry ∧
        HEq (L'.charts s).unitaryFrame (S.atlas.charts s).unitaryFrame ∧
        (L'.charts s).isotropy = (S.atlas.charts s).isotropy) ∧
      (∀ T : ASDAdjoint.Section E,
        ASDAdjoint.SmoothSection E' J' (transport T) ↔ ASDAdjoint.SmoothSection E S.adjoint T) ∧
      (∀ (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E S.adjoint T →
        ∀ (q : P') (v : Z), HEq (value E' J' Aref' D' (transport T) q v)
          (value E S.adjoint S.reference S.nativeAdjoint T q (dComp q v))) ∧
      (∀ (s : Completion.Surface d) (T : ASDAdjoint.Section E),
        ASDAdjoint.localLift E' (L'.charts s) (transport T) = ASDAdjoint.localLift E (S.atlas.charts s) T) ∧
      (∀ (s : Completion.Surface d) (C : Z → Z →L[ℝ] F →L[ℝ] F),
        ASDAdjoint.CoverConnectionCondition E' (L'.charts s) J' Aref'.val.val D' C ↔
        ASDAdjoint.CoverConnectionCondition E (S.atlas.charts s) S.adjoint S.reference.val.val S.nativeAdjoint C) ∧
      (∀ s : Completion.Surface d, ∃ C : Z → Z →L[ℝ] F →L[ℝ] F,
        ASDAdjoint.CoverConnectionCondition E' (L'.charts s) J' Aref'.val.val D' C) ∧
      letI : FiberBundle F V := J'.fiberBundle
      letI : VectorBundle ℝ F V := J'.vectorBundle
      ∀ a : P',
        @Measurable P' (F →L[ℝ] F) (borel P') (borel (F →L[ℝ] F))
          (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F V a).symmL ℝ q)) ∧
        @Measurable P' (F →L[ℝ] F) (borel P') (borel (F →L[ℝ] F))
          (fun q => ((trivializationAt F V a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F V q).symmL ℝ q)) := by
  intro K d ν omega S hGeometry G E G' E' M' R' Aref' hF W A B outer inner oldBundle newBundle
    P P' Z dComp transportS referenceValue value hAtlas hNorm hHerm hReal hTower hTop
    hFiber hComplex hVector hNormal hN hProjection hReference
  obtain ⟨L', hReduction, hFrames, _⟩ :=
    OriginalASDSameOrbifoldAtlasKeepsItsActualNormalReduction.the_same_orbifold_atlas_keeps_its_actual_normal_reduction
      K d ν omega G G' E E' S.metricData M' S.normalReduction R' S.atlas
      hF hAtlas hNorm hHerm hReal hTower hTop hFiber hComplex hVector hNormal hN hProjection
      hGeometry.atlasReduction
  obtain ⟨J, hAdj, _, _, _, hOriginalSmooth, hAdjointSmooth⟩ :=
    OriginalASDSamePhysicalAdjointBundleKeepsItsSmoothSections.the_same_physical_adjoint_bundle_keeps_its_smooth_sections
      K d G G' E E' S.adjoint hF hAtlas hNorm hHerm hReal hTower hTop hFiber hComplex hVector
  obtain ⟨selected, _, _, _, _, hSelected, hBorel⟩ :=
    OriginalAdjointGeometryHasActualBorelPreferredFrames.the_original_adjoint_geometry_has_actual_borel_preferred_frame_readouts
      G' E' J
  let transport (T : ASDAdjoint.Section E) (q : P') : ASDAdjoint.Fiber E' q :=
    cast (congrFun hAdj.symm q) (T q)
  let D' := NativeAdjointConnectionConstruction.nativeAdjointConnection E' selected Aref'
  have hSmooth (T : ASDAdjoint.Section E) :
      ASDAdjoint.SmoothSection E' selected (transport T) ↔ ASDAdjoint.SmoothSection E S.adjoint T :=
    (hSelected (transport T)).trans (hAdjointSmooth T)
  have hDeriv :=
    OriginalASDSamePhysicalAdjointReferenceKeepsItsNativeDerivative.the_same_physical_adjoint_reference_keeps_its_native_derivative
      K d G G' E E' S.adjoint selected S.reference Aref' S.nativeAdjoint hF hAdj
      hNorm hHerm hReal hTower hTop hFiber hComplex hVector
      (fun s hs => (hOriginalSmooth s).mpr hs) (fun T hT => (hSmooth T).mpr hT) hReference
  have hSameChart (p : Completion.Surface d) :
      (L'.charts p).chart.chart = (S.atlas.charts p).chart.chart :=
    (congrArg ASDGeometry.AdaptedNormalChart.chart (hFrames p).1).trans
      ((hNormal p).trans
        (congrArg ASDGeometry.AdaptedNormalChart.chart (hGeometry.atlasReduction.1 p)).symm)
  let F := ASDAdjoint.AdjointModel
  have hCover (p : Completion.Surface d) :
      (∀ T : ASDAdjoint.Section E,
        ASDAdjoint.localLift E' (L'.charts p) (transport T) = ASDAdjoint.localLift E (S.atlas.charts p) T) ∧
      ∀ C : Z → Z →L[ℝ] F →L[ℝ] F,
        ASDAdjoint.CoverConnectionCondition E' (L'.charts p) selected Aref'.val.val D' C ↔
        ASDAdjoint.CoverConnectionCondition E (S.atlas.charts p) S.adjoint S.reference.val.val S.nativeAdjoint C := by
    have hChart := hSameChart p
    have hFrame := (hFrames p).2.2.1
    apply OriginalASDSameOrbifoldChartKeepsItsActualCoverConnection.the_same_orbifold_chart_keeps_its_actual_cover_connection
      K d ν omega G G' E E' (S.atlas.charts p) (L'.charts p)
      S.adjoint selected S.reference Aref' S.nativeAdjoint D' hAdj
    all_goals assumption
  refine ⟨selected, L', hAdj, hReduction, hFrames, hSmooth, hDeriv,
    (fun p => (hCover p).1), (fun p => (hCover p).2), ?_, hBorel⟩
  intro p
  obtain ⟨C, hC⟩ := hGeometry.coverConnection p
  exact ⟨C, ((hCover p).2 C).mpr hC⟩

#print axioms the_same_measured_raw_keeps_its_actual_orbifold_adjoint_data
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRawHasItsActualOrbifoldAdjointData
