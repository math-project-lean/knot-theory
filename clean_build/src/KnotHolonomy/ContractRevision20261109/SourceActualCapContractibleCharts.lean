import KnotHolonomy.ContractRevision20261109.SourceActualCapNormalTubePair
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
Actual contractible OPEN surface charts of the same SOURCE cap, including
its boundary. They are inverse images of small half-plane balls in the
original maximal chart. The choice precedes the covering degree, all
loops, fibre points and lift choices. No new topology hypothesis is used.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Filter Topology Metric Manifold
open scoped Topology Manifold ContDiff unitInterval

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapContractibleCharts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapNormalTubePair

/-- A relative half-plane ball in the original model topology. -/
def halfPlaneBall (a : HalfPlane) (r : ℝ) : Set HalfPlane :=
  boundaryModel ⁻¹' ball (boundaryModel a) r

theorem halfPlaneBall_isOpen (a : HalfPlane) (r : ℝ) :
    IsOpen (halfPlaneBall a r) := isOpen_ball.preimage boundaryModel.continuous

/-- The literal convex ambient model of that relative ball. -/
def halfPlaneBallModel (a : HalfPlane) (r : ℝ) : Set Plane :=
  {v | 0≤v 0} ∩ ball (boundaryModel a) r

theorem halfPlaneBallModel_convex (a : HalfPlane) (r : ℝ) :
    Convex ℝ (halfPlaneBallModel a r) := by
  apply Convex.inter _ (convex_ball _ _)
  intro u hu v hv s t hs ht hst
  change 0≤(s • u+t • v) 0
  simpa using add_nonneg (mul_nonneg hs hu) (mul_nonneg ht hv)

theorem halfPlaneBallModel_range (a : HalfPlane) (r : ℝ)
    (z : halfPlaneBallModel a r) : z.val∈range boundaryModel := by
  simpa only [range_modelWithCornersEuclideanHalfSpace,mem_ofPred_eq] using z.property.1

def halfPlaneBallHomeomorph (a : HalfPlane) (r : ℝ) :
    halfPlaneBall a r ≃ₜ halfPlaneBallModel a r where
  toFun z := ⟨boundaryModel z.val,⟨by
    have h : boundaryModel z.val∈range boundaryModel := mem_range_self _
    simpa only [range_modelWithCornersEuclideanHalfSpace,mem_ofPred_eq] using h,z.property⟩⟩
  invFun z := ⟨boundaryModel.symm z.val,by
    change boundaryModel (boundaryModel.symm z.val)∈ball (boundaryModel a) r
    rw [boundaryModel.right_inv (halfPlaneBallModel_range a r z)]
    exact z.property.2⟩
  left_inv z := Subtype.ext (boundaryModel.left_inv z.val)
  right_inv z := Subtype.ext (boundaryModel.right_inv (halfPlaneBallModel_range a r z))
  continuous_toFun := (boundaryModel.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (boundaryModel.continuous_symm.comp continuous_subtype_val).subtype_mk _

theorem halfPlaneBall_contractible (a : HalfPlane) (r : ℝ) (hr : 0<r) :
    ContractibleSpace (halfPlaneBall a r) := by
  have h0 : 0≤boundaryModel a 0 := by
    have h : boundaryModel a∈range boundaryModel := mem_range_self _
    simpa only [range_modelWithCornersEuclideanHalfSpace,mem_ofPred_eq] using h
  have hne : (halfPlaneBallModel a r).Nonempty :=
    ⟨boundaryModel a,h0,by simpa only [mem_ball,dist_self] using hr⟩
  letI : ContractibleSpace (halfPlaneBallModel a r) :=
    (halfPlaneBallModel_convex a r).contractibleSpace hne
  exact (halfPlaneBallHomeomorph a r).contractibleSpace_iff.mpr inferInstance

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capSurfaceBall (p : CapSurface x) (r : ℝ) : Set (CapSurface x) :=
  (capSurfaceChart x d p).source ∩
    (capSurfaceChart x d p) ⁻¹' halfPlaneBall (capSurfaceChart x d p p) r

theorem capSurfaceBall_isOpen (p : CapSurface x) (r : ℝ) :
    IsOpen (capSurfaceBall x d p r) := by
  exact (capSurfaceChart x d p).isOpen_inter_preimage (halfPlaneBall_isOpen _ _)

theorem capSurfaceBall_self (p : CapSurface x) (r : ℝ) (hr : 0<r) :
    p∈capSurfaceBall x d p r :=
  ⟨capSurfaceChart_source x d p,mem_ball_self hr⟩

def capSurfaceBallHomeomorph (p : CapSurface x) (r : ℝ)
    (h : halfPlaneBall (capSurfaceChart x d p p) r⊆(capSurfaceChart x d p).target) :
    capSurfaceBall x d p r ≃ₜ halfPlaneBall (capSurfaceChart x d p p) r where
  toFun z := ⟨capSurfaceChart x d p z.val,z.property.2⟩
  invFun z := ⟨(capSurfaceChart x d p).symm z.val,
    ⟨(capSurfaceChart x d p).map_target (h z.property),by
      change capSurfaceChart x d p ((capSurfaceChart x d p).symm z.val)∈halfPlaneBall (capSurfaceChart x d p p) r
      rw [(capSurfaceChart x d p).right_inv (h z.property)]
      exact z.property⟩⟩
  left_inv z := Subtype.ext ((capSurfaceChart x d p).left_inv z.property.1)
  right_inv z := Subtype.ext ((capSurfaceChart x d p).right_inv (h z.property))
  continuous_toFun := ((capSurfaceChart x d p).continuousOn.comp_continuous
    continuous_subtype_val (fun z => z.property.1)).subtype_mk _
  continuous_invFun := ((capSurfaceChart x d p).symm.continuousOn.comp_continuous
    continuous_subtype_val (fun z => h z.property)).subtype_mk _

theorem capSurfaceBall_contractible (p : CapSurface x) (r : ℝ) (hr : 0<r)
    (h : halfPlaneBall (capSurfaceChart x d p p) r⊆(capSurfaceChart x d p).target) :
    ContractibleSpace (capSurfaceBall x d p r) := by
  letI := halfPlaneBall_contractible (capSurfaceChart x d p p) r hr
  exact (capSurfaceBallHomeomorph x d p r h).contractibleSpace_iff.mpr inferInstance

theorem exists_capSurfaceChartRadius (p : CapSurface x) :
    ∃ r : ℝ, 0<r ∧ halfPlaneBall (capSurfaceChart x d p p) r⊆(capSurfaceChart x d p).target := by
  let e := capSurfaceChart x d p
  let V : Set Plane := boundaryModel.symm ⁻¹' e.target
  have hV : IsOpen V := e.open_target.preimage boundaryModel.continuous_symm
  have hpV : boundaryModel (e p)∈V := by
    change boundaryModel.symm (boundaryModel (e p))∈e.target
    rw [boundaryModel.left_inv]
    exact e.map_source (capSurfaceChart_source x d p)
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hV _ hpV
  refine ⟨r,hr,?_⟩
  intro z hz
  have h := hsub hz
  change boundaryModel.symm (boundaryModel z)∈e.target at h
  rwa [boundaryModel.left_inv] at h

def capContractibleChartRadius (p : CapSurface x) : ℝ :=
  (exists_capSurfaceChartRadius x d p).choose

theorem capContractibleChartRadius_pos (p : CapSurface x) :
    0<capContractibleChartRadius x d p :=
  (exists_capSurfaceChartRadius x d p).choose_spec.1

theorem capContractibleChartRadius_target (p : CapSurface x) :
    halfPlaneBall (capSurfaceChart x d p p) (capContractibleChartRadius x d p)⊆
      (capSurfaceChart x d p).target :=
  (exists_capSurfaceChartRadius x d p).choose_spec.2

def capContractibleChart (p : CapSurface x) : Set (CapSurface x) :=
  capSurfaceBall x d p (capContractibleChartRadius x d p)

theorem capContractibleChart_isOpen (p : CapSurface x) :
    IsOpen (capContractibleChart x d p) := capSurfaceBall_isOpen x d p _

theorem capContractibleChart_self (p : CapSurface x) : p∈capContractibleChart x d p :=
  capSurfaceBall_self x d p _ (capContractibleChartRadius_pos x d p)

theorem capContractibleChart_contractible (p : CapSurface x) :
    ContractibleSpace (capContractibleChart x d p) :=
  capSurfaceBall_contractible x d p _ (capContractibleChartRadius_pos x d p)
    (capContractibleChartRadius_target x d p)

theorem capContractibleChart_simplyConnected (p : CapSurface x) :
    SimplyConnectedSpace (capContractibleChart x d p) := by
  letI := capContractibleChart_contractible x d p
  infer_instance

theorem capContractibleChart_locallyPathConnected (p : CapSurface x) :
    LocallyPathConnectedSpace (capContractibleChart x d p) := by
  letI : LocallyPathConnectedSpace (CapSurface x) := SurfaceLocalGeometry.locallyPathConnected
  exact (capContractibleChart_isOpen x d p).locallyPathConnectedSpace

def capContractibleChartPoint (p : CapSurface x) : capContractibleChart x d p :=
  ⟨p,capContractibleChart_self x d p⟩

/-- The selected actual half-chart identifies with a literal convex set. -/
def capContractibleChartModel (p : CapSurface x) : Set Plane :=
  halfPlaneBallModel (capSurfaceChart x d p p) (capContractibleChartRadius x d p)

def capContractibleChartCoordinates (p : CapSurface x) :
    capContractibleChart x d p ≃ₜ capContractibleChartModel x d p :=
  (capSurfaceBallHomeomorph x d p _ (capContractibleChartRadius_target x d p)).trans
    (halfPlaneBallHomeomorph _ _)

theorem capContractibleChartModel_convex (p : CapSurface x) :
    Convex ℝ (capContractibleChartModel x d p) := halfPlaneBallModel_convex _ _

/-- The contraction is inside the selected actual chart and fixes its center. -/
def capContractibleChartModelContraction (p : CapSurface x) :
    (ContinuousMap.id (capContractibleChartModel x d p)).Homotopy
      (ContinuousMap.const _ (capContractibleChartCoordinates x d p (capContractibleChartPoint x d p))) where
  toFun tz := ⟨(1-(tz.1:ℝ)) • tz.2.val+(tz.1:ℝ) •
    (capContractibleChartCoordinates x d p (capContractibleChartPoint x d p)).val,
    capContractibleChartModel_convex x d p tz.2.property
      (capContractibleChartCoordinates x d p (capContractibleChartPoint x d p)).property
      (sub_nonneg.mpr tz.1.property.2) tz.1.property.1 (by ring)⟩
  continuous_toFun := (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).subtype_mk _
  map_zero_left z := by apply Subtype.ext; simp
  map_one_left z := by apply Subtype.ext; simp

def capContractibleChartContraction (p : CapSurface x) :
    (ContinuousMap.id (capContractibleChart x d p)).Homotopy
      (ContinuousMap.const _ (capContractibleChartPoint x d p)) where
  toFun tz := (capContractibleChartCoordinates x d p).symm
    (capContractibleChartModelContraction x d p (tz.1,capContractibleChartCoordinates x d p tz.2))
  continuous_toFun := (capContractibleChartCoordinates x d p).symm.continuous.comp
    ((capContractibleChartModelContraction x d p).continuous.comp
      (continuous_fst.prodMk ((capContractibleChartCoordinates x d p).continuous.comp continuous_snd)))
  map_zero_left z := by
    have h : capContractibleChartModelContraction x d p
        (0,capContractibleChartCoordinates x d p z)=capContractibleChartCoordinates x d p z :=
      (capContractibleChartModelContraction x d p).map_zero_left _
    exact (congrArg (capContractibleChartCoordinates x d p).symm h).trans
      ((capContractibleChartCoordinates x d p).symm_apply_apply z)
  map_one_left z := by
    have h : capContractibleChartModelContraction x d p
        (1,capContractibleChartCoordinates x d p z)=
        capContractibleChartCoordinates x d p (capContractibleChartPoint x d p) :=
      (capContractibleChartModelContraction x d p).map_one_left _
    exact (congrArg (capContractibleChartCoordinates x d p).symm h).trans
      ((capContractibleChartCoordinates x d p).symm_apply_apply _)

theorem capContractibleChartContraction_fixed (p : CapSurface x) (t : unitInterval) :
    capContractibleChartContraction x d p (t,capContractibleChartPoint x d p)=
      capContractibleChartPoint x d p := by
  change (capContractibleChartCoordinates x d p).symm
    (capContractibleChartModelContraction x d p
      (t,capContractibleChartCoordinates x d p (capContractibleChartPoint x d p)))=_
  have he : capContractibleChartModelContraction x d p
      (t,capContractibleChartCoordinates x d p (capContractibleChartPoint x d p))=
      capContractibleChartCoordinates x d p (capContractibleChartPoint x d p) := by
    apply Subtype.ext
    change (1-(t:ℝ)) • _+(t:ℝ) • _=_
    rw [←add_smul,sub_add_cancel,one_smul]
  rw [he]
  exact (capContractibleChartCoordinates x d p).symm_apply_apply _

#print axioms capContractibleChart_simplyConnected
#print axioms capContractibleChartContraction
#print axioms capContractibleChartContraction_fixed
end KnotHolonomy.ContractRevision20261109.SourceActualCapContractibleCharts
