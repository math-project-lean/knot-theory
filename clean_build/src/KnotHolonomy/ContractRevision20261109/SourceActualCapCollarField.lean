import KnotHolonomy.ContractRevision20261109.SourceActualCapNormalCharts

/-!
Actual ambient collar fields near the boundary of the unchanged SOURCE cap.
The field is the derivative of the actual inverse immersion chart in a
generated tangential direction, divided by its actual radial-definer speed.
Every resulting field is tangent to the same whole cap and has d rho(X)=1.
No collar, tubular neighborhood, covering, or Sobolev identification is an input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapCollarField
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry
open SurfaceLocalGeometry SurfaceBoundaryDefiningFunction
open PositiveSurfaceSphereBridge (maximalChart_mvfderiv)
open SeifertRadialPushIn (ballDefiner ballDefiner_contDiff)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

private theorem cap_mvfderiv_germ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : CapSurface x → F} {p : CapSurface x} (he : f =ᶠ[𝓝 p] g) :
    mvfderiv boundaryModel f p = mvfderiv boundaryModel g p := by
  unfold mvfderiv
  rw [he.mfderiv_eq]
  ext v
  rfl

theorem capAmbientChart_inverse_derivative (p : CapSurface x) (y : E4)
    (hy : y ∈ (capAmbientChart x d p).source) :
    (fderiv ℝ (capAmbientChart x d p).symm (capAmbientChart x d p y)).comp
      (fderiv ℝ (capAmbientChart x d p) y) = ContinuousLinearMap.id ℝ E4 := by
  let C := capAmbientChart x d p
  have hC := (capAmbientChart_smooth x d p).1.contDiffAt (C.open_source.mem_nhds hy)
  have hI := (capAmbientChart_smooth x d p).2.contDiffAt
    (C.open_target.mem_nhds (C.map_source hy))
  have he : (C.symm ∘ C) =ᶠ[𝓝 y] id := by
    filter_upwards [C.open_source.mem_nhds hy] with z hz
    exact C.left_inv hz
  have hh := (hI.differentiableAt (by simp)).hasFDerivAt.comp y
    (hC.differentiableAt (by simp)).hasFDerivAt
  exact ((hh.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id y))

/-- Literal derivative of the same embedding in the actual immersion charts. -/
theorem capAmbientChart_embedding_derivative (p q : CapSurface x)
    (hq : q ∈ (capSurfaceChart x d p).source)
    (w : TangentSpace boundaryModel q) :
    fderiv ℝ (capAmbientChart x d p) ((sourceCap x d).map q)
      (mvfderiv boundaryModel (sourceCap x d).map q w) =
        (mvfderiv boundaryModel ((capSurfaceChart x d p).extend boundaryModel) q w,0) := by
  let C := capAmbientChart x d p
  let e := (capSurfaceChart x d p).extend boundaryModel
  let J := ContinuousLinearMap.inl ℝ Plane ℂ
  have hC := (capAmbientChart_smooth x d p).1.contDiffAt
    (C.open_source.mem_nhds (capAmbientChart_maps_cap x d p q hq))
  have he := (capSurfaceChart x d p).contMDiffAt_extend
    (capSurfaceChart_maximal x d p) hq
  have hEq : (C ∘ (sourceCap x d).map) =ᶠ[𝓝 q] (J ∘ e) := by
    filter_upwards [(capSurfaceChart x d p).open_source.mem_nhds hq] with z hz
    exact capAmbientChart_cap_value x d p z hz
  have hD := congrArg (fun L => L w) (cap_mvfderiv_germ x hEq)
  rw [mvfderiv_comp_apply q (hC.contMDiffAt.mdifferentiableAt (by simp))
    ((sourceCap x d).map.contMDiff.mdifferentiableAt (by simp)),
    mvfderiv_comp_apply q (J.contDiff.contMDiff.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
      (he.mdifferentiableAt (by simp)),mvfderiv_eq_fderiv,mvfderiv_eq_fderiv,
    J.fderiv] at hD
  exact hD

theorem capSurfaceChart_derivative_surjective (p q : CapSurface x)
    (hq : q ∈ (capSurfaceChart x d p).source) :
    Surjective (mvfderiv boundaryModel ((capSurfaceChart x d p).extend boundaryModel) q) := by
  rw [maximalChart_mvfderiv _ (capSurfaceChart_maximal x d p) q hq]
  have hx : extChartAt boundaryModel q q ∈
      (boundaryModel.extendCoordChange (chartAt HalfPlane q) (capSurfaceChart x d p)).source := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact ⟨q,⟨mem_chart_source HalfPlane q,hq⟩,rfl⟩
  exact ((transitionDerivative_isInvertible _ _ (IsManifold.chart_mem_maximalAtlas q)
    (capSurfaceChart_maximal x d p) hx).surjective).comp
      (tangentSpaceCastModel boundaryModel q).surjective

def capLocalTangentField (p : CapSurface x) (a : Plane) (y : E4) : E4 :=
  fderiv ℝ (capAmbientChart x d p).symm (capAmbientChart x d p y) (a,0)

theorem capLocalTangentField_contDiffAt (p : CapSurface x) (a : Plane) (y : E4)
    (hy : y ∈ (capAmbientChart x d p).source) :
    ContDiffAt ℝ ∞ (capLocalTangentField x d p a) y := by
  let C := capAmbientChart x d p
  have hC := (capAmbientChart_smooth x d p).1.contDiffAt (C.open_source.mem_nhds hy)
  have hI := (capAmbientChart_smooth x d p).2.contDiffAt
    (C.open_target.mem_nhds (C.map_source hy))
  exact ((hI.fderiv_right (m := ∞) (by simp)).comp y hC).clm_apply contDiffAt_const

theorem capLocalTangentField_derivative (p q : CapSurface x)
    (hq : q ∈ (capSurfaceChart x d p).source)
    (w : TangentSpace boundaryModel q) :
    capLocalTangentField x d p
      (mvfderiv boundaryModel ((capSurfaceChart x d p).extend boundaryModel) q w)
      ((sourceCap x d).map q) = mvfderiv boundaryModel (sourceCap x d).map q w := by
  unfold capLocalTangentField
  rw [←capAmbientChart_embedding_derivative x d p q hq w]
  exact congrArg (fun L : E4 →L[ℝ] E4 => L (mvfderiv boundaryModel (sourceCap x d).map q w))
    (capAmbientChart_inverse_derivative x d p _ (capAmbientChart_maps_cap x d p q hq))

/-- Tangency is to the actual whole divisor, with no independently supplied tangent field. -/
theorem capLocalTangentField_mem_tangent (p q : CapSurface x) (a : Plane)
    (hq : (sourceCap x d).map q ∈ capChartWindow x d p) :
    capLocalTangentField x d p a ((sourceCap x d).map q) ∈
      (mvfderiv boundaryModel (sourceCap x d).map q).range := by
  have hs := capChartWindow_preimage x d p q hq
  obtain ⟨w,hw⟩ := capSurfaceChart_derivative_surjective x d p q hs a
  exact ⟨w,by rw [←hw,capLocalTangentField_derivative x d p q hs w]; rfl⟩

def capInitialInwardDirection (p : CapSurface x) : Plane :=
  mvfderiv boundaryModel ((capSurfaceChart x d p).extend boundaryModel) p
    (chartTangent p normalVector)

def capLocalRadialSpeed (p : CapSurface x) (y : E4) : ℝ :=
  fderiv ℝ ballDefiner y
    (capLocalTangentField x d p (capInitialInwardDirection x d p) y)

theorem capLocalRadialSpeed_contDiffAt (p : CapSurface x) (y : E4)
    (hy : y ∈ (capAmbientChart x d p).source) :
    ContDiffAt ℝ ∞ (capLocalRadialSpeed x d p) y :=
  (ballDefiner_contDiff.contDiffAt.fderiv_right (m := ∞) (by simp)).clm_apply
    (capLocalTangentField_contDiffAt x d p _ y hy)

theorem capLocalRadialSpeed_positive (p : CapSurface x)
    (hp : boundaryModel.IsBoundaryPoint p) :
    0 < capLocalRadialSpeed x d p ((sourceCap x d).map p) := by
  unfold capLocalRadialSpeed capInitialInwardDirection
  rw [capLocalTangentField_derivative x d p p (capSurfaceChart_source x d p)]
  have hh := sourceCap_neat_inward x d p hp
  rw [mvfderiv_comp_apply p (ballDefiner_contDiff.contMDiff.mdifferentiableAt (by simp))
    ((sourceCap x d).map.contMDiff.mdifferentiableAt (by simp)),mvfderiv_eq_fderiv] at hh
  exact hh

def capLocalCollarWindow (p : CapSurface x) : Set E4 :=
  capChartWindow x d p ∩ {y | 0 < capLocalRadialSpeed x d p y}

theorem capLocalCollarWindow_isOpen (p : CapSurface x) : IsOpen (capLocalCollarWindow x d p) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hs := (capLocalRadialSpeed_contDiffAt x d p y hy.1.1).continuousAt
  exact inter_mem ((capChartWindow_isOpen x d p).mem_nhds hy.1)
    (hs.preimage_mem_nhds (Ioi_mem_nhds hy.2))

theorem capLocalCollarWindow_contains (p : CapSurface x)
    (hp : boundaryModel.IsBoundaryPoint p) :
    (sourceCap x d).map p ∈ capLocalCollarWindow x d p :=
  ⟨capChartWindow_contains x d p,capLocalRadialSpeed_positive x d p hp⟩

def capLocalCollarField (p : CapSurface x) (y : E4) : E4 :=
  (capLocalRadialSpeed x d p y)⁻¹ •
    capLocalTangentField x d p (capInitialInwardDirection x d p) y

theorem capLocalCollarField_contDiffAt (p : CapSurface x) (y : E4)
    (hy : y ∈ capLocalCollarWindow x d p) :
    ContDiffAt ℝ ∞ (capLocalCollarField x d p) y :=
  ((capLocalRadialSpeed_contDiffAt x d p y hy.1.1).inv hy.2.ne').smul
    (capLocalTangentField_contDiffAt x d p _ y hy.1.1)

theorem capLocalCollarField_definer_speed (p : CapSurface x) (y : E4)
    (hy : y ∈ capLocalCollarWindow x d p) :
    fderiv ℝ ballDefiner y (capLocalCollarField x d p y) = 1 := by
  rw [capLocalCollarField,map_smul]
  exact inv_mul_cancel₀ hy.2.ne'

theorem capLocalCollarField_tangent (p q : CapSurface x)
    (hq : (sourceCap x d).map q ∈ capLocalCollarWindow x d p) :
    capLocalCollarField x d p ((sourceCap x d).map q) ∈
      (mvfderiv boundaryModel (sourceCap x d).map q).range :=
  Submodule.smul_mem _ _ (capLocalTangentField_mem_tangent x d p q _ hq.1)

/-- Actual compactness selects finitely many generated collar-field windows. -/
theorem capLocalCollarWindow_finite_boundary_cover :
    ∃ ps : Finset (CapSurface x),
      sourceCapDivisor x d ∩ Metric.sphere (0 : E4) 1 ⊆
        ⋃ p ∈ ps, capLocalCollarWindow x d p := by
  classical
  apply ((sourceCapDivisor_isCompact x d).inter_right Metric.isClosed_sphere).elim_finite_subcover
    (capLocalCollarWindow x d) (capLocalCollarWindow_isOpen x d)
  rintro y ⟨⟨p,rfl⟩,hp⟩
  have hnorm : ‖(sourceCap x d).map p‖=1 := mem_sphere_zero_iff_norm.mp hp
  exact mem_iUnion.mpr ⟨p,capLocalCollarWindow_contains x d p
    ((sourceCap x d).norm_eq_one_iff p |>.mp hnorm)⟩

#print axioms capAmbientChart_embedding_derivative
#print axioms capLocalCollarWindow_contains
#print axioms capLocalCollarField_definer_speed
#print axioms capLocalCollarField_tangent
#print axioms capLocalCollarWindow_finite_boundary_cover
end KnotHolonomy.ContractRevision20261109.SourceActualCapCollarField
