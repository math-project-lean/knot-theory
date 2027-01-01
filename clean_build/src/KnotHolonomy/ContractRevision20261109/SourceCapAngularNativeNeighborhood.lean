import KnotHolonomy.ContractRevision20261109.SourceCapAngularNativeDifferential

/-! Actual finite angular points are read in the SAME internally selected
contractible cap chart and bounded positive native tube. The radius and all
domain/nonzero conditions are supplied here, before any loop or cover order.
No longitudinal character value is set to zero. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapAngularNativeNeighborhood
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapPositiveNormalCoordinates SourceActualCapLocalNativeTube
open SourceActualCapContractibleCharts SourceActualCapLocalBaseRetraction
open SourceCapAngularNormalBox SourceCapAngularNormalDifferential SourceCapAngularInverseCoordinates
open SourceCapAngularLocalHomotopy SourceCapAngularNativeDifferential SourceNormalLinearization
open SourceActualCapInteriorLocalDiffeomorph SourceCapLocalMeridianWinding
open SourceNativeProductAngleCover

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capAngularInverseBase_continuousOn (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    ContinuousOn (capAngularInverseBase x d p hp) (capAngularInverseDomain x d p hp) := by
  have hi:=((capSourceInteriorLocalDiffeo x d p hp).contMDiffOn_invFun).continuousOn
  exact hi.fst.comp
    (((capAngularNormalPoint_continuous x d).comp (continuous_const.prodMk continuous_id)).continuousOn)
    (fun _ h=>h)

theorem capAngularNativeInverse_continuousOn (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    ContinuousOn (capAngularNativeInverse x d p hp) (capAngularInverseDomain x d p hp) := by
  have hb:=capAngularInverseBase_continuousOn x d p hp
  have hA:=((capPositiveNormalInverse_smooth x d).continuous).comp_continuousOn hb
  exact nativeNormalPair.symm.continuous.comp_continuousOn
    (hA.clm_apply (capAngularInverseCoordinates_continuousOn x d p hp))

theorem exists_capAngularNativeRadius (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    ∃r:ℝ,0<r ∧ r≤capAngularBoxWidth x d ∧
      (∀w:ℝ×ℝ,‖w‖≤r→w∈capAngularInverseDomain x d p hp ∧
        capAngularInverseBase x d p hp w∈capContractibleChart x d p ∧
        ‖capAngularNativeInverse x d p hp w‖<capLocalNativeRadius x d) ∧
      ∀w:ℝ×ℝ,‖w‖≤r→w≠0→∀s:I,
        normalLinearBlend (capAngularNativeDerivative x d p) (capAngularNativeInverse x d p hp) s w≠0 := by
  obtain ⟨a,ha,hbound⟩:=exists_normalLinearization_radius (capAngularNativeDerivative x d p)
    (capAngularNativeInverse x d p hp) (capAngularNativeInverse_zero x d p hp)
    (capAngularNativeInverse_hasFDerivAt x d p hp)
  have hD:∀ᶠ w:ℝ×ℝ in 𝓝 0,w∈capAngularInverseDomain x d p hp:=
    (capAngularInverseDomain_open x d p hp).mem_nhds (capAngularInverseDomain_zero x d p hp)
  have hB:∀ᶠ w:ℝ×ℝ in 𝓝 0,capAngularInverseBase x d p hp w∈capContractibleChart x d p:=by
    apply (capAngularInverseBase_smoothAt x d p hp).continuousAt
    apply (capContractibleChart_isOpen x d p).mem_nhds
    rw [capAngularInverseBase_zero]
    exact capContractibleChart_self x d p
  have hN:∀ᶠ w:ℝ×ℝ in 𝓝 0,‖capAngularNativeInverse x d p hp w‖<capLocalNativeRadius x d:=by
    have hm:(ball (0:E2) (capLocalNativeRadius x d))∈𝓝 (capAngularNativeInverse x d p hp 0):=by
      rw [capAngularNativeInverse_zero]
      exact isOpen_ball.mem_nhds (mem_ball_self (capLocalNativeRadius_pos x d))
    have hh:=(capAngularNativeInverse_hasFDerivAt x d p hp).continuousAt hm
    change ∀ᶠ w:ℝ×ℝ in 𝓝 0,capAngularNativeInverse x d p hp w∈
      ball (0:E2) (capLocalNativeRadius x d) at hh
    simpa only [mem_ball,dist_zero_right] using hh
  have hall:∀ᶠ w:ℝ×ℝ in 𝓝 0,w∈capAngularInverseDomain x d p hp ∧
      capAngularInverseBase x d p hp w∈capContractibleChart x d p ∧
      ‖capAngularNativeInverse x d p hp w‖<capLocalNativeRadius x d:=hD.and (hB.and hN)
  obtain ⟨b,hb,hball⟩:=Metric.eventually_nhds_iff.mp hall
  refine ⟨min a (min (b/2) (capAngularBoxWidth x d)),
    lt_min ha (lt_min (half_pos hb) (capAngularBoxWidth_pos x d)),
    (min_le_right _ _).trans (min_le_right _ _),?_,?_⟩
  · intro w hw
    apply hball
    rw [dist_zero_right]
    exact (hw.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hb)
  · intro w hw hw0 s
    exact hbound w (hw.trans (min_le_left _ _)) hw0 s

def capAngularNativeRadius (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) : ℝ :=
  (exists_capAngularNativeRadius x d p hp).choose

theorem capAngularNativeRadius_pos (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    0<capAngularNativeRadius x d p hp := (exists_capAngularNativeRadius x d p hp).choose_spec.1

theorem capAngularNativeRadius_box (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    capAngularNativeRadius x d p hp≤capAngularBoxWidth x d :=
  (exists_capAngularNativeRadius x d p hp).choose_spec.2.1

theorem capAngularNativeRadius_domains (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p)
    (w : ℝ×ℝ) (hw : ‖w‖≤capAngularNativeRadius x d p hp) :
    w∈capAngularInverseDomain x d p hp ∧
      capAngularInverseBase x d p hp w∈capContractibleChart x d p ∧
      ‖capAngularNativeInverse x d p hp w‖<capLocalNativeRadius x d :=
  (exists_capAngularNativeRadius x d p hp).choose_spec.2.2.1 w hw

theorem capAngularNativeRadius_blend_nonzero (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p)
    (w : ℝ×ℝ) (hw : ‖w‖≤capAngularNativeRadius x d p hp) (hw0 : w≠0) (s : I) :
    normalLinearBlend (capAngularNativeDerivative x d p) (capAngularNativeInverse x d p hp) s w≠0 :=
  (exists_capAngularNativeRadius x d p hp).choose_spec.2.2.2 w hw hw0 s

theorem capAngularNativeInverse_nonzero (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p)
    (w : ℝ×ℝ) (hw : ‖w‖≤capAngularNativeRadius x d p hp) (hw0 : w≠0) :
    capAngularNativeInverse x d p hp w≠0 := by
  simpa only [normalLinearBlend_one] using capAngularNativeRadius_blend_nonzero x d p hp w hw hw0 1

abbrev CapAngularNativeBall (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :=
  closedBall (0:ℝ×ℝ) (capAngularNativeRadius x d p hp)

theorem capAngularNativeBall_norm (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p)
    (w : CapAngularNativeBall x d p hp) : ‖w.val‖≤capAngularNativeRadius x d p hp :=
  mem_closedBall_zero_iff.mp w.property

def capAngularNativeParameters (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    C(CapAngularNativeBall x d p hp,
      capContractibleChart x d p×ball (0:E2) (capLocalNativeRadius x d)) where
  toFun w:=(⟨capAngularInverseBase x d p hp w.val,
    (capAngularNativeRadius_domains x d p hp w.val (capAngularNativeBall_norm x d p hp w)).2.1⟩,
    ⟨capAngularNativeInverse x d p hp w.val,by
      rw [mem_ball,dist_zero_right]
      exact (capAngularNativeRadius_domains x d p hp w.val (capAngularNativeBall_norm x d p hp w)).2.2⟩)
  continuous_toFun:=by
    have hmap:∀w:CapAngularNativeBall x d p hp,w.val∈capAngularInverseDomain x d p hp:=
      fun w=>(capAngularNativeRadius_domains x d p hp w.val (capAngularNativeBall_norm x d p hp w)).1
    exact ((capAngularInverseBase_continuousOn x d p hp).comp_continuous continuous_subtype_val hmap).subtype_mk _ |>.prodMk
      (((capAngularNativeInverse_continuousOn x d p hp).comp_continuous continuous_subtype_val hmap).subtype_mk _)

theorem capAngularNativeParameters_actual (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p)
    (w : CapAngularNativeBall x d p hp) :
    (capLocalNativeTube x d p (capAngularNativeParameters x d p hp w)).val=
      capAngularNormalPoint x d p w.val := by
  rw [capLocalNativeTube_value]
  change SourceActualCapRelativeNormalMap.capRelativeNormalMap x d
    (capAngularInverseBase x d p hp w.val)
    (capPositiveNormalFrame x d (capAngularInverseBase x d p hp w.val)
      (nativeNormalPair (capAngularNativeInverse x d p hp w.val)))=_
  rw [capAngularNativeInverse,ContinuousLinearEquiv.apply_symm_apply,capPositiveNormalInverse_right]
  let e:=capSourceInteriorLocalDiffeo x d p hp
  have ht:capAngularNormalPoint x d p w.val∈e.target:=
    (capAngularNativeRadius_domains x d p hp w.val (capAngularNativeBall_norm x d p hp w)).1
  exact (capSourceInteriorLocalDiffeo_actual x d p hp
    (e.symm (capAngularNormalPoint x d p w.val)) (e.map_target ht)).trans (e.right_inv ht)

abbrev CapAngularNativePuncture (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :=
  {w:ℝ×ℝ // ‖w‖≤capAngularNativeRadius x d p hp ∧ w≠0}

def capAngularNativePuncturedParameters (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    C(CapAngularNativePuncture x d p hp,CapLocalPuncturedParameters x d p) where
  toFun w:=(⟨capAngularInverseBase x d p hp w.val,
    (capAngularNativeRadius_domains x d p hp w.val w.property.1).2.1⟩,
    ⟨capAngularNativeInverse x d p hp w.val,
      capAngularNativeInverse_nonzero x d p hp w.val w.property.1 w.property.2,
      (capAngularNativeRadius_domains x d p hp w.val w.property.1).2.2⟩)
  continuous_toFun:=by
    have hmap:∀w:CapAngularNativePuncture x d p hp,w.val∈capAngularInverseDomain x d p hp:=
      fun w=>(capAngularNativeRadius_domains x d p hp w.val w.property.1).1
    exact ((capAngularInverseBase_continuousOn x d p hp).comp_continuous continuous_subtype_val hmap).subtype_mk _ |>.prodMk
      (((capAngularNativeInverse_continuousOn x d p hp).comp_continuous continuous_subtype_val hmap).subtype_mk _)

theorem capAngularNativePuncturedParameters_actual (p : CapSurface x)
    (hp : boundaryModel.IsInteriorPoint p) (w : CapAngularNativePuncture x d p hp) :
    ((capLocalNativePuncturedTube x d p (capAngularNativePuncturedParameters x d p hp w)).val:E4)=
      capAngularNormalPoint x d p w.val :=
  capAngularNativeParameters_actual x d p hp ⟨w.val,mem_closedBall_zero_iff.mpr w.property.1⟩

#print axioms exists_capAngularNativeRadius
#print axioms capAngularNativePuncturedParameters_actual
end KnotHolonomy.ContractRevision20261109.SourceCapAngularNativeNeighborhood
