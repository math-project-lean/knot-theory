import KnotHolonomy.ContractRevision20261109.SourceActualCapSphereCollar

/-!
The actual generated ambient field, read in the same cap immersion charts.
Its normal component vanishes on the whole cap in each genuine chart and
its inward coordinate is strictly positive at the actual boundary.  This
prepares one-sided cap-flow invariance without assuming a pair collar.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapTangentDynamics
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry SurfaceBoundaryDefiningFunction
open PositiveSurfaceSphereBridge (maximalChart_mvfderiv)
open SeifertRadialPushIn (ballDefiner ballDefiner_contDiff tau tau_boundary_covector
  tau_boundary_differential scale)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCollarField SourceActualCapSphereCoordinates

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev capField : E4 → E4 := (actualCapSphereFlowData x d).field

theorem capField_boundary_definer_speed (y : E4) (hy : y∈sphere (0 : E4) 1) :
    fderiv ℝ ballDefiner y (capField x d y)=1 := by
  have he : (fun t : ℝ => ballDefiner (capFlow x d y t)) =ᶠ[𝓝 0] id := by
    filter_upwards [Ioo_mem_nhds
      (neg_neg_of_pos (actualCapSphereFlowData x d).width_pos)
      (actualCapSphereFlowData x d).width_pos] with t ht
    exact (actualCapSphereFlowData x d).time y hy t ht
  have hd := (ballDefiner_contDiff.differentiable (by simp) (capFlow x d y 0)).hasFDerivAt.comp_hasDerivAt 0
    ((actualCapSphereFlowData x d).ode y 0)
  have hd' := hd.congr_of_eventuallyEq he.symm
  have h := hd'.unique (hasDerivAt_id (0 : ℝ))
  simpa only [capFlow,capField,(actualCapSphereFlowData x d).zero] using h

def capChartField (p : CapSurface x) (z : Plane × ℂ) : Plane × ℂ :=
  fderiv ℝ (capAmbientChart x d p) ((capAmbientChart x d p).symm z)
    (capField x d ((capAmbientChart x d p).symm z))

theorem capChartField_smooth (p : CapSurface x) :
    ContDiffOn ℝ ∞ (capChartField x d p) (capAmbientChart x d p).target := by
  intro z hz
  let C := capAmbientChart x d p
  have hi := (capAmbientChart_smooth x d p).2.contDiffAt (C.open_target.mem_nhds hz)
  have hc := (capAmbientChart_smooth x d p).1.contDiffAt
    (C.open_source.mem_nhds (C.map_target hz))
  exact (((hc.fderiv_right (m := ∞) (by simp)).comp z hi).clm_apply
    ((actualCapSphereFlowData x d).field_smooth.contDiffAt.comp z hi)).contDiffWithinAt

theorem capChartField_cap_value (p q : CapSurface x)
    (hq : q∈(capSurfaceChart x d p).source) :
    capChartField x d p ((capAmbientChart x d p) ((sourceCap x d).map q)) =
      fderiv ℝ (capAmbientChart x d p) ((sourceCap x d).map q)
        (capField x d ((sourceCap x d).map q)) := by
  unfold capChartField
  rw [(capAmbientChart x d p).left_inv (capAmbientChart_maps_cap x d p q hq)]

theorem capChartField_normal_zero (p q : CapSurface x)
    (hq : q∈(capSurfaceChart x d p).source) :
    (capChartField x d p (((capSurfaceChart x d p).extend boundaryModel q),0)).2=0 := by
  rw [←capAmbientChart_cap_value x d p q hq,capChartField_cap_value x d p q hq]
  obtain ⟨v,hv⟩ := (actualCapSphereFlowData x d).tangent q
  change mvfderiv boundaryModel (sourceCap x d).map q v=capField x d ((sourceCap x d).map q) at hv
  rw [←hv,capAmbientChart_embedding_derivative x d p q hq v]

/-- Positivity is derived from the original radial cap, not installed as a field. -/
theorem capField_preferred_inward (p : CapSurface x)
    (hp : boundaryModel.IsBoundaryPoint p) (v : TangentSpace boundaryModel p)
    (hv : mvfderiv boundaryModel (sourceCap x d).map p v=capField x d ((sourceCap x d).map p)) :
    0 < (tangentSpaceCastModel boundaryModel p v) 0 := by
  have hderiv : mvfderiv boundaryModel (ballDefiner ∘ (sourceCap x d).map) p v=1 := by
    rw [mvfderiv_comp_apply p (ballDefiner_contDiff.contMDiff.mdifferentiableAt (by simp))
      ((sourceCap x d).map.contMDiff.mdifferentiableAt (by simp)),mvfderiv_eq_fderiv]
    change fderiv ℝ ballDefiner ((sourceCap x d).map p)
      (mvfderiv boundaryModel (sourceCap x d).map p v)=1
    rw [hv]
    exact capField_boundary_definer_speed x d _
      (mem_sphere_zero_iff_norm.mpr ((sourceCap x d).norm_eq_one_iff p |>.mpr hp))
  rw [(sourceCap x d).definer_derivative,
    tau_boundary_covector (sourceCapSphereEmbedding x d) p hp v] at hderiv
  have hδ := (sourceCap x d).delta_pos
  have hs : 0 < scale (sourceCapSphereEmbedding x d) (sourceCap x d).delta p :=
    lt_trans (by norm_num) ((sourceCap x d).scale_bounds p).1
  have hk := (tau_boundary_differential (sourceCapSphereEmbedding x d) p hp).1
  have hmul : 0 < 2 * (sourceCap x d).delta *
      scale (sourceCapSphereEmbedding x d) (sourceCap x d).delta p *
      mvfderiv boundaryModel (tau (sourceCapSphereEmbedding x d)) p (chartTangent p normalVector) := by
    positivity
  have he : 0 < (2 * (sourceCap x d).delta *
      scale (sourceCapSphereEmbedding x d) (sourceCap x d).delta p *
      mvfderiv boundaryModel (tau (sourceCapSphereEmbedding x d)) p (chartTangent p normalVector)) *
      normalCoordinate (tangentSpaceCastModel boundaryModel p v) := by
    rw [mul_assoc]
    rw [hderiv]
    norm_num
  exact (mul_pos_iff_of_pos_left hmul).mp he

theorem capChartField_boundary_inward (p : CapSurface x)
    (hp : boundaryModel.IsBoundaryPoint p) :
    0 < (capChartField x d p (((capSurfaceChart x d p).extend boundaryModel p),0)).1 0 := by
  have hs := capSurfaceChart_source x d p
  rw [←capAmbientChart_cap_value x d p p hs,capChartField_cap_value x d p p hs]
  obtain ⟨v,hv⟩ := (actualCapSphereFlowData x d).tangent p
  change mvfderiv boundaryModel (sourceCap x d).map p v=capField x d ((sourceCap x d).map p) at hv
  rw [←hv,capAmbientChart_embedding_derivative x d p p hs v]
  have hin := capField_preferred_inward x d p hp v hv
  obtain ⟨ha,ht,_⟩ := transition_at_boundary_point (chartAt HalfPlane p) (capSurfaceChart x d p)
    (IsManifold.chart_mem_maximalAtlas p) (capSurfaceChart_maximal x d p)
    (mem_chart_source HalfPlane p) hs hp
  rw [maximalChart_mvfderiv _ (capSurfaceChart_maximal x d p) p hs,
    ContinuousLinearMap.comp_apply,linearMap_normal_coordinates]
  change 0 < (tangentSpaceCastModel boundaryModel p v) 0 *
      transitionDerivative (chartAt HalfPlane p) (capSurfaceChart x d p)
        ((chartAt HalfPlane p).extend boundaryModel p) normalVector 0 +
    (tangentSpaceCastModel boundaryModel p v) 1 *
      transitionDerivative (chartAt HalfPlane p) (capSurfaceChart x d p)
        ((chartAt HalfPlane p).extend boundaryModel p) tangentVector 0
  rw [ht,mul_zero,add_zero]
  exact mul_pos hin ha

#print axioms capChartField_smooth
#print axioms capChartField_normal_zero
#print axioms capChartField_boundary_inward
end KnotHolonomy.ContractRevision20261109.SourceActualCapTangentDynamics
