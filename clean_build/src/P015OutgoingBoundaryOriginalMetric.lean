import P015OutgoingBoundaryPhysical

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceSmoothTensorPullback
open SourceCapPuncturedSpherePhysical SourceCapCommonCollarExtension SourceCapAmbientSphereMetric
open SourceCapMetricBoundaryCoverage SourceCapMatchedCollarMetric
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020 NativeProductEndSmoothOneForm NativeProductEndCoordinateChart
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
variable (B : GG41OriginalSelection x d n S hn anchor)

/-- The unchanged cap tensor at every regular original boundary point is the
same original physical tensor at raw time exactly 2. -/
theorem outgoingRegularBoundary_original_metric (hS : S.GeometryConditions) :
    letI := outgoingBoundaryChartedSpace x d n hn
    letI := capFilledChartedSpace x d n hn
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (fun y : outgoingRegularBoundaryOpen x d n => outgoingBoundaryMetric x d n hn B.g y.val) =
      smoothTensorPullback (modelWithCornersSelf ℝ (Fin 3 → ℝ)) (𝓡 4)
        (nativeProductEndPoint S.completion true ∘ outgoingRegularBoundaryEnd x d n)
        S.metricData.metric.tensor := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := outgoingBoundary_smoothAtlas x d n hn
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let J := modelWithCornersSelf ℝ (Fin 3 → ℝ)
  let I := modelWithCornersEuclideanHalfSpace 4
  let f := fun y : outgoingRegularBoundaryOpen x d n => y.val.val.1
  let e := capExtendedSpherePhysical x d n hn S anchor
  have hf : ContMDiff J I ∞ f :=
    (outgoingBoundary_cap_smooth x d n hn).comp contMDiff_subtype_val
  have heq : e ∘ f = nativeProductEndPoint S.completion true ∘ outgoingRegularBoundaryEnd x d n := by
    funext y
    change nativeProductEndPoint S.completion true
      (capExtendedSphereProduct x d n hn anchor y.val.val.1) = _
    rw [outgoingRegularBoundaryEnd_value_anchor]
    rfl
  rw [← heq, outgoingRegularBoundaryMetric_pullback x d n hn B.g]
  funext y
  ext u v
  have hySphere : f y ∈ capPuncturedSphereOpen x d n :=
    (outgoingRegularBoundaryToSphere x d n y).property
  have he : ContMDiffAt I (𝓡 4) ∞ e (f y) :=
    (capExtendedSpherePhysical_smoothOn x d n hn S anchor).contMDiffAt
      ((capPuncturedSphereOpen x d n).isOpen.mem_nhds hySphere)
  have hD := mfderiv_comp y (he.mdifferentiableAt (by simp)) ((hf y).mdifferentiableAt (by simp))
  rcases B.physical with ⟨_,_,_,_,_,_,_,_,_,_,_,hboundary,_,_,_,_,hg⟩
  have hboundaryY : f y ∈ capProjectedBoundary x d n := by
    change ‖(capBranchedProjection x d n y.val.val.1).val‖=1
    have he : (capBranchedProjection x d n y.val.val.1).val = y.val.val.2.val := y.val.property
    rw [he]
    simpa only [Metric.mem_sphere,dist_zero_right] using y.val.val.2.property
  have hgY : B.g (f y) = capAmbientSphereTensor x d n hn S anchor (f y) :=
    (hg (f y) (hboundary hboundaryY)).trans
      (capMatchedCollarTensor_on_common x d n hn S hS anchor (f y) hySphere)
  change B.g (f y) (mfderiv J I f y u) (mfderiv J I f y v) =
    S.metricData.metric.tensor (e (f y))
      (mfderiv J (𝓡 4) (e ∘ f) y u) (mfderiv J (𝓡 4) (e ∘ f) y v)
  rw [hgY]
  have hDu : mfderiv J (𝓡 4) (e ∘ f) y u =
      mfderiv I (𝓡 4) e (f y) (mfderiv J I f y u) := congrArg (fun L => L u) hD
  have hDv : mfderiv J (𝓡 4) (e ∘ f) y v =
      mfderiv I (𝓡 4) e (f y) (mfderiv J I f y v) := congrArg (fun L => L v) hD
  exact (capAmbientSphereTensor_apply x d n hn S anchor (f y)
    (mfderiv J I f y u) (mfderiv J I f y v)).trans
    (congrArg₂ (fun a b => S.metricData.metric.tensor (e (f y)) a b) hDu.symm hDv.symm)

#print axioms outgoingRegularBoundary_original_metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
