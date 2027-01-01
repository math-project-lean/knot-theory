import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentRadialSheetLift
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts SourceActualCapRadialCurtain
open SourceActualCapSlitContraction SourceActualCapCyclicCover
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledAxisLimit
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

private theorem currentRadial_mem_closedBall (q : CapSurface x × I) :
    q.2.val • (sourceCap x d).map q.1 ∈ closedBall (0:E4) 1 := by
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg q.2.property.1,
    capMap_norm_eq_radialScale]
  exact (mul_le_of_le_one_left (le_of_lt (capRadialScale_pos x d q.1)) q.2.property.2).trans
    (capRadialScale_bounds x d q.1).2

def currentRadialClosedProjection :
    C(CapSurface x × I,SeifertRadialPushIn.ClosedBall4) where
  toFun q := ⟨q.2.val • (sourceCap x d).map q.1,currentRadial_mem_closedBall x d q⟩
  continuous_toFun := ((continuous_subtype_val.comp continuous_snd).smul
    ((sourceCap x d).map.contMDiff.continuous.comp continuous_fst)).subtype_mk _

def currentRadialFilled (n : ℕ) (e : CurrentRadialOriginFiber x d n)
    (q : CapSurface x × unitInterval) : CapFilledCarrier x d n :=
  if h : q.2.val<1 then
    capCoverInclusion x d n (currentRadialSheetLift x d n e
      (q.1,⟨q.2.val,q.2.property.1,h⟩))
  else capBranchInclusion x d n q.1

theorem currentRadialFilled_interior (n : ℕ) (e : CurrentRadialOriginFiber x d n)
    (q : CapSurface x × unitInterval) (h : q.2.val<1) :
    currentRadialFilled x d n e q=capCoverInclusion x d n
      (currentRadialSheetLift x d n e (q.1,⟨q.2.val,q.2.property.1,h⟩)) := by
  unfold currentRadialFilled
  rw [dif_pos h]

theorem currentRadialFilled_axis (n : ℕ) (e : CurrentRadialOriginFiber x d n) (p : CapSurface x) :
    currentRadialFilled x d n e (p,1)=capBranchInclusion x d n p := by
  exact dif_neg (show ¬(p,(1:unitInterval)).2.val<1 from lt_irrefl (1:ℝ))

theorem currentRadialFilled_zero (n : ℕ) (e : CurrentRadialOriginFiber x d n) (p : CapSurface x) :
    currentRadialFilled x d n e (p,0)=capCoverInclusion x d n e.val := by
  exact (currentRadialFilled_interior x d n e (p,0) zero_lt_one).trans
    (congrArg (capCoverInclusion x d n) (currentRadialSheetLift_zero x d n e p))

theorem currentRadialFilled_projection (n : ℕ) (e : CurrentRadialOriginFiber x d n)
    (q : CapSurface x × unitInterval) :
    capBranchedProjection x d n (currentRadialFilled x d n e q)=currentRadialClosedProjection x d q := by
  by_cases h : q.2.val<1
  · rw [currentRadialFilled_interior x d n e q h,capBranchedProjection_cover]
    exact congrArg (fun z : SourceCapComplement x d => z.val)
      (currentRadialSheetLift_projection x d n e (q.1,⟨q.2.val,q.2.property.1,h⟩))
  · have ht : q.2.val=1 := le_antisymm q.2.property.2 (le_of_not_gt h)
    unfold currentRadialFilled
    rw [dif_neg h]
    apply Subtype.ext
    change (sourceCap x d).map q.1=q.2.val • (sourceCap x d).map q.1
    rw [ht,one_smul]

def capRadialInteriorLocus : Set (CapSurface x × unitInterval) := {q | q.2.val<1}

theorem capRadialInteriorLocus_isOpen : IsOpen (capRadialInteriorLocus x) :=
  isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const

def capRadialInteriorParameters : C(capRadialInteriorLocus x,CapRadialOpenParameters x) where
  toFun q := (q.val.1,⟨q.val.2.val,q.val.2.property.1,q.property⟩)
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)

theorem currentRadialFilled_continuousOn_interior (n : ℕ) (e : CurrentRadialOriginFiber x d n) :
    ContinuousOn (currentRadialFilled x d n e) (capRadialInteriorLocus x) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (fun q : capRadialInteriorLocus x => currentRadialFilled x d n e q.val)=
      fun q => capCoverInclusion x d n
        (currentRadialSheetLift x d n e (capRadialInteriorParameters x q)) := by
    funext q
    exact currentRadialFilled_interior x d n e q.val q.property
  change Continuous (fun q : capRadialInteriorLocus x => currentRadialFilled x d n e q.val)
  rw [he]
  exact (capCoverInclusion_continuous x d n).comp
    ((currentRadialSheetLift x d n e).continuous.comp (capRadialInteriorParameters x).continuous)

theorem currentRadialFilled_continuous (n : ℕ) (hn : 0<n) (e : CurrentRadialOriginFiber x d n) :
    Continuous (currentRadialFilled x d n e) := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases h : q.2.val<1
  · exact (currentRadialFilled_continuousOn_interior x d n e).continuousAt
      ((capRadialInteriorLocus_isOpen x).mem_nhds h)
  · have ht : q.2=1 := Subtype.ext (le_antisymm q.2.property.2 (le_of_not_gt h))
    have hq : currentRadialFilled x d n e q=capBranchInclusion x d n q.1 := by
      unfold currentRadialFilled
      rw [dif_neg h]
    change Tendsto (currentRadialFilled x d n e) (𝓝 q) (𝓝 (currentRadialFilled x d n e q))
    rw [hq]
    apply tendsto_axis_of_projection x d n hn q.1
    have hc := (currentRadialClosedProjection x d).continuous.tendsto q
    have hvalue : currentRadialClosedProjection x d q=capAxisPointInBall x d q.1 := by
      apply Subtype.ext
      change q.2.val • (sourceCap x d).map q.1=(sourceCap x d).map q.1
      rw [ht]
      exact one_smul _ _
    rw [hvalue] at hc
    simpa only [currentRadialFilled_projection] using hc

def currentRadialFilledMap (n : ℕ) (hn : 0<n) (e : CurrentRadialOriginFiber x d n) :
    C(CapSurface x × unitInterval,CapFilledCarrier x d n) :=
  ⟨currentRadialFilled x d n e,currentRadialFilled_continuous x d n hn e⟩

theorem currentRadialFilledMap_projection (n : ℕ) (hn : 0<n) (e : CurrentRadialOriginFiber x d n)
    (q : CapSurface x × unitInterval) :
    capBranchedProjection x d n (currentRadialFilledMap x d n hn e q)=currentRadialClosedProjection x d q :=
  currentRadialFilled_projection x d n e q

theorem currentRadialFilledMap_zero (n : ℕ) (hn : 0<n) (e : CurrentRadialOriginFiber x d n) (p : CapSurface x) :
    currentRadialFilledMap x d n hn e (p,0)=capCoverInclusion x d n e.val :=
  currentRadialFilled_zero x d n e p

theorem currentRadialFilledMap_axis (n : ℕ) (hn : 0<n) (e : CurrentRadialOriginFiber x d n) (p : CapSurface x) :
    currentRadialFilledMap x d n hn e (p,1)=capBranchInclusion x d n p :=
  currentRadialFilled_axis x d n e p


#print axioms currentRadialFilledMap
#print axioms currentRadialFilledMap_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
