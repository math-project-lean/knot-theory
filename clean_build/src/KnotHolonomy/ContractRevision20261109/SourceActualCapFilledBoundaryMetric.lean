import KnotHolonomy.ContractRevision20261109.SourceActualCapFilledNativeMetric

/-! Actual native metric neighborhoods of the SAME filled cap boundary.
The local unit root, positive smooth tensor and preserved branch projection
are supplied together from the cap construction. No metric or root supplier
is an added hypothesis. Global chart agreement and volume remain separate. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapFilledBoundaryMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryTube SourceActualCapBoundaryNormal SourceActualCapIntrinsicCollar
open SourceActualCapBoundaryNormalTrivialization SourceActualCapNativeBoundaryGerm
open SourceActualCapNativeHalfMetric SourceActualCapNativeRootMetric
open SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFilledTubeDiffeomorph
open SourceActualCapFilledMetricCoordinates SourceActualCapFilledNativeMetric

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def capFilledNativeWindow (p : CapSurface x) (U : Set (CapCollarSource x d)) :
    Set (capFilledSmoothTubeImage x d n hn p) :=
  {y | (capFilledPositiveCoordinates x d n hn p y).1 ∈ capIntrinsicCollarRegion x d ∧
    (capFilledCollarCoordinates x d n hn p y).1 ∈ U}

theorem capFilledNativeWindow_isOpen (p : CapSurface x) (U : Set (CapCollarSource x d))
    (hU : IsOpen U) : IsOpen (capFilledNativeWindow x d n hn p U) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hb : {z : capFilledSmoothTubeImage x d n hn p |
      (capFilledPositiveCoordinates x d n hn p z).1 ∈ capIntrinsicCollarRegion x d} ∈ 𝓝 y :=
    ((capFilledPositiveCoordinates_smooth x d n hn p).fst.continuous.continuousAt).preimage_mem_nhds
      ((capIntrinsicCollarRegion_isOpen x d).mem_nhds hy.1)
  have he : {z : capFilledSmoothTubeImage x d n hn p |
      (capFilledCollarCoordinates x d n hn p z).1 ∈ U} ∈ 𝓝 y :=
    (capFilledCollarCoordinates_smoothAt x d n hn p y hy.1).fst.continuousAt.preimage_mem_nhds
      (hU.mem_nhds hy.2)
  exact inter_mem hb he

def CapFilledNativeMetricOn (p : CapSurface x) (e : NativeCollarRoot x d)
    (O : Set (capFilledSmoothTubeImage x d n hn p)) : Prop :=
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  (∀ y ∈ O, ∀ u v : TangentSpace (𝓡∂ 4) y,
    capFilledNativeTensor x d n hn p e y u v = capFilledNativeTensor x d n hn p e y v u) ∧
  (∀ y ∈ O, ∀ u : TangentSpace (𝓡∂ 4) y,
    u ≠ 0 → 0 < capFilledNativeTensor x d n hn p e y u u) ∧
  ContMDiffOn (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞
    (fun z : TangentBundle (𝓡∂ 4) (capFilledSmoothTubeImage x d n hn p) =>
      capFilledNativeTensor x d n hn p e z.proj z.2 z.2) {z | z.proj ∈ O}

/-- One concrete choice supplies the metric and the projection readback
on a genuine open neighborhood of the actual filled point. -/
theorem exists_capFilledNativeBoundaryMetric (p : CapSurface x)
    (y0 : capFilledSmoothTubeImage x d n hn p)
    (hy0 : (capFilledPositiveCoordinates x d n hn p y0).1 ∈ capIntrinsicCollarRegion x d)
    (ht0 : (capFilledCollarCoordinates x d n hn p y0).1.2.val < capNativeCollarWidth x d) :
    ∃ U : Set (CapCollarSource x d), IsOpen U ∧
      ∃ e : NativeCollarRoot x d,
      IsOpen (capFilledNativeWindow x d n hn p U) ∧ y0 ∈ capFilledNativeWindow x d n hn p U ∧
      CapFilledNativeMetricOn x d n hn p e (capFilledNativeWindow x d n hn p U) ∧
      ∀ y ∈ capFilledNativeWindow x d n hn p U,
        (capBranchedProjection x d n y.val).val =
          capBoundaryTube x d (((capFilledCollarCoordinates x d n hn p y).1.1,
            coverMap n (e (capFilledCollarCoordinates x d n hn p y)).2),
            (capFilledCollarCoordinates x d n hn p y).1.2.val) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨U,hU,hqU,hdepth,e,hes,het,hread,hpos,hsmooth⟩ :=
    exists_capNativeRootMetric x d n hn (capFilledCollarCoordinates x d n hn p y0).1 ht0
  have hsub : capFilledNativeWindow x d n hn p U ⊆ capFilledNativeMetricRegion x d n hn p e := by
    intro y hy
    exact ⟨hy.1,hes ⟨hy.2,mem_univ _⟩⟩
  refine ⟨U,hU,e,capFilledNativeWindow_isOpen x d n hn p U hU,⟨hy0,hqU⟩,?_,?_⟩
  · refine ⟨fun y _ u v => capFilledNativeTensor_symmetric x d n hn p e y u v,?_,?_⟩
    · intro y hy u hu
      have hb : (e (capFilledCollarCoordinates x d n hn p y)).1 =
          (capFilledCollarCoordinates x d n hn p y).1 :=
        (hread _ hy.2 _).1
      have ht : (e (capFilledCollarCoordinates x d n hn p y)).1.2.val < capCollarWidth x d := by
        rw [hb]
        exact (hdepth hy.2).trans (capNativeCollarWidth_lt x d)
      exact capFilledNativeTensor_positive x d n hn p e y (hsub hy) ht u hu
    · exact (capFilledNativeTensor_quadratic_smooth x d n hn p e).mono (fun _ hz => hsub hz)
  · intro y hy
    exact (capFilledCollarCoordinates_projection x d n hn p y hy.1).trans
      (hread _ hy.2 _).2.2

#print axioms exists_capFilledNativeBoundaryMetric
end KnotHolonomy.ContractRevision20261109.SourceActualCapFilledBoundaryMetric
