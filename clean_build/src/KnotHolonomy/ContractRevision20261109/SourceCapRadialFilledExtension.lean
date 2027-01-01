import KnotHolonomy.ContractRevision20261109.SourceCapFilledAxisLimit
import KnotHolonomy.ContractRevision20261109.SourceActualCapRadialMembrane

/-!
The SAME actual radial slit sheet extends continuously through the SAME
filled axis, for every original cap point including its boundary. The
parameter space is literally CapSurface × [0,1], endpoints and positive
deck are exact, and no endpoint continuity is supplied as an input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Metric
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapRadialFilledExtension
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCyclicCover SourceActualCapSlitSheets SourceActualCapSlitDeck
open SourceActualCapRadialMembrane SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFilledAxisLimit SourceCapFullDiskTransition

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capRadialFilled (n : ℕ) (e : CapSlitCoverFiber x d n)
    (q : CapSurface x × unitInterval) : CapFilledCarrier x d n :=
  if h : q.2.val<1 then
    capCoverInclusion x d n (capRadialLiftSheet x d n e
      (q.1,⟨q.2.val,q.2.property.1,h⟩))
  else capBranchInclusion x d n q.1

theorem capRadialFilled_interior (n : ℕ) (e : CapSlitCoverFiber x d n)
    (q : CapSurface x × unitInterval) (h : q.2.val<1) :
    capRadialFilled x d n e q=capCoverInclusion x d n
      (capRadialLiftSheet x d n e (q.1,⟨q.2.val,q.2.property.1,h⟩)) := by
  unfold capRadialFilled
  rw [dif_pos h]

theorem capRadialFilled_axis (n : ℕ) (e : CapSlitCoverFiber x d n) (p : CapSurface x) :
    capRadialFilled x d n e (p,1)=capBranchInclusion x d n p := by
  exact dif_neg (show ¬(p,(1:unitInterval)).2.val<1 from lt_irrefl (1:ℝ))

theorem capRadialFilled_zero (n : ℕ) (e : CapSlitCoverFiber x d n) (p : CapSurface x) :
    capRadialFilled x d n e (p,0)=capCoverInclusion x d n e.val := by
  exact (capRadialFilled_interior x d n e (p,0) zero_lt_one).trans
    (congrArg (capCoverInclusion x d n) (capRadialLiftSheet_zero x d n e p))

theorem capRadialFilled_projection (n : ℕ) (e : CapSlitCoverFiber x d n)
    (q : CapSurface x × unitInterval) :
    capBranchedProjection x d n (capRadialFilled x d n e q)=capRadialClosedProjection x d q := by
  by_cases h : q.2.val<1
  · rw [capRadialFilled_interior x d n e q h,capBranchedProjection_cover]
    exact congrArg (fun z : SourceCapComplement x d => z.val)
      (capRadialLiftSheet_projection x d n e (q.1,⟨q.2.val,q.2.property.1,h⟩))
  · have ht : q.2.val=1 := le_antisymm q.2.property.2 (le_of_not_gt h)
    unfold capRadialFilled
    rw [dif_neg h]
    apply Subtype.ext
    change (sourceCap x d).map q.1=q.2.val • (sourceCap x d).map q.1
    rw [ht,one_smul]

theorem capRadialFilled_positiveDeck (n : ℕ) (e : CapSlitCoverFiber x d n)
    (q : CapSurface x × unitInterval) :
    capFilledPositiveDeck x d n (capRadialFilled x d n e q)=
      capRadialFilled x d n (capSlitDeckIndex x d n e) q := by
  by_cases h : q.2.val<1
  · simp only [capRadialFilled,dif_pos h]
    change capCoverInclusion x d n
      (SourceActualCapPositiveDeck.capPositiveDeck x d n
        (capRadialLiftSheet x d n e (q.1,⟨q.2.val,q.2.property.1,h⟩)))=_
    exact congrArg (capCoverInclusion x d n)
      (capRadialLiftSheet_positiveDeck x d n e (q.1,⟨q.2.val,q.2.property.1,h⟩))
  · simp only [capRadialFilled,dif_neg h,capFilledPositiveDeck_axis]

def capRadialInteriorLocus : Set (CapSurface x × unitInterval) := {q | q.2.val<1}

theorem capRadialInteriorLocus_isOpen : IsOpen (capRadialInteriorLocus x) :=
  isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const

def capRadialInteriorParameters : C(capRadialInteriorLocus x,CapRadialOpenParameters x) where
  toFun q := (q.val.1,⟨q.val.2.val,q.val.2.property.1,q.property⟩)
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)

theorem capRadialFilled_continuousOn_interior (n : ℕ) (e : CapSlitCoverFiber x d n) :
    ContinuousOn (capRadialFilled x d n e) (capRadialInteriorLocus x) := by
  rw [continuousOn_iff_continuous_restrict]
  have he : (fun q : capRadialInteriorLocus x => capRadialFilled x d n e q.val)=
      fun q => capCoverInclusion x d n
        (capRadialLiftSheet x d n e (capRadialInteriorParameters x q)) := by
    funext q
    exact capRadialFilled_interior x d n e q.val q.property
  change Continuous (fun q : capRadialInteriorLocus x => capRadialFilled x d n e q.val)
  rw [he]
  exact (capCoverInclusion_continuous x d n).comp
    ((capRadialLiftSheet x d n e).continuous.comp (capRadialInteriorParameters x).continuous)

theorem capRadialFilled_continuous (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n) :
    Continuous (capRadialFilled x d n e) := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases h : q.2.val<1
  · exact (capRadialFilled_continuousOn_interior x d n e).continuousAt
      ((capRadialInteriorLocus_isOpen x).mem_nhds h)
  · have ht : q.2=1 := Subtype.ext (le_antisymm q.2.property.2 (le_of_not_gt h))
    have hq : capRadialFilled x d n e q=capBranchInclusion x d n q.1 := by
      unfold capRadialFilled
      rw [dif_neg h]
    change Tendsto (capRadialFilled x d n e) (𝓝 q) (𝓝 (capRadialFilled x d n e q))
    rw [hq]
    apply tendsto_axis_of_projection x d n hn q.1
    have hc := (capRadialClosedProjection x d).continuous.tendsto q
    have hvalue : capRadialClosedProjection x d q=capAxisPointInBall x d q.1 := by
      apply Subtype.ext
      change q.2.val • (sourceCap x d).map q.1=(sourceCap x d).map q.1
      rw [ht]
      exact one_smul _ _
    rw [hvalue] at hc
    simpa only [capRadialFilled_projection] using hc

def capRadialFilledMap (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n) :
    C(CapSurface x × unitInterval,CapFilledCarrier x d n) :=
  ⟨capRadialFilled x d n e,capRadialFilled_continuous x d n hn e⟩

theorem capRadialFilledMap_projection (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n)
    (q : CapSurface x × unitInterval) :
    capBranchedProjection x d n (capRadialFilledMap x d n hn e q)=capRadialClosedProjection x d q :=
  capRadialFilled_projection x d n e q

theorem capRadialFilledMap_zero (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n) (p : CapSurface x) :
    capRadialFilledMap x d n hn e (p,0)=capCoverInclusion x d n e.val :=
  capRadialFilled_zero x d n e p

theorem capRadialFilledMap_axis (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n) (p : CapSurface x) :
    capRadialFilledMap x d n hn e (p,1)=capBranchInclusion x d n p :=
  capRadialFilled_axis x d n e p

theorem capRadialFilledMap_positiveDeck (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n)
    (q : CapSurface x × unitInterval) :
    capFilledPositiveDeck x d n (capRadialFilledMap x d n hn e q)=
      capRadialFilledMap x d n hn (capSlitDeckIndex x d n e) q :=
  capRadialFilled_positiveDeck x d n e q

#print axioms capRadialFilled_continuous
#print axioms capRadialFilledMap
#print axioms capRadialFilledMap_positiveDeck
end KnotHolonomy.ContractRevision20261109.SourceCapRadialFilledExtension
