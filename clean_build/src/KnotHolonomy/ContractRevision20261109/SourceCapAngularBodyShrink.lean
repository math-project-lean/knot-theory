import KnotHolonomy.ContractRevision20261109.SourceCapAngularMembrane
import KnotHolonomy.ContractRevision20261109.SourceCapRadialFilledExtension

/-! Shrink the literal angular radial body in the SAME filled cap.
The limiting map is the original radial membrane. The only branch points
are the actual zero-angle, terminal-radius points, where continuity is
proved from the original native-radius axis limit. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Metric
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapAngularBodyShrink
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapNormalCharts SourceActualCapRadialCurtain SourceActualCapSlitContraction
open SourceActualCapRadialMembrane SourceActualCapSlitSheets SourceActualCapCyclicCover
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledAxisLimit
open SourceCapRadialFilledExtension SourceCapAngularCone SourceCapAngularMembrane
open SourceActualCurtainNormalRibbon SourceActualCurtainRibbonInjectivity
open SeifertRadialPushIn (ClosedBall4)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev AngularBodyShrinkParameters := I×(CapSurface x×I)

def angularBodyShrinkPoint (b : ℝ) (q : AngularBodyShrinkParameters x) : E4 :=
  angularRadialPoint x d q.2.1 ((q.1:ℝ)*b) (capRadialScale x d q.2.1*(q.2.2:ℝ))

theorem shrinkAngle_bound (b : ℝ) (s : I) : ‖(s:ℝ)*b‖≤‖b‖ := by
  rw [norm_mul,Real.norm_of_nonneg s.property.1]
  exact mul_le_of_le_one_left (norm_nonneg b) s.property.2

theorem angularBodyShrinkPoint_continuous (b : ℝ) : Continuous (angularBodyShrinkPoint x d b) :=
  (((capRadialScale_continuous x d).comp (continuous_fst.comp continuous_snd)).mul
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).smul
      ((curtainRibbonAmbient_smooth x d).continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const)))

theorem angularBodyShrinkPoint_in_ball (b : ℝ) (q : AngularBodyShrinkParameters x) :
    angularBodyShrinkPoint x d b q∈closedBall (0:E4) 1 := by
  rw [mem_closedBall_zero_iff]
  change ‖angularRadialPoint x d q.2.1 _ _‖≤1
  rw [angularRadialPoint_norm x d _ _ _ (angularBodyRadius_mem x d q.2.1 q.2.2).1]
  exact (angularBodyRadius_mem x d q.2.1 q.2.2).2

def angularBodyShrinkBall (b : ℝ) : C(AngularBodyShrinkParameters x,ClosedBall4) where
  toFun q:=⟨angularBodyShrinkPoint x d b q,angularBodyShrinkPoint_in_ball x d b q⟩
  continuous_toFun:=(angularBodyShrinkPoint_continuous x d b).subtype_mk _

def angularBodyShrinkLocus (b : ℝ) : Set (AngularBodyShrinkParameters x) :=
  {q | (q.1:ℝ)*b≠0 ∨ (q.2.2:ℝ)<1}

theorem angularBodyShrinkLocus_open (b : ℝ) : IsOpen (angularBodyShrinkLocus x b) :=
  (isClosed_eq ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    continuous_const).isOpen_compl.union
    (isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)) continuous_const)

theorem angularBodyShrinkPoint_not_curtain (b : ℝ)
    (hb : ‖b‖≤curtainRibbonWidth x d) (q : AngularBodyShrinkParameters x)
    (hq : q∈angularBodyShrinkLocus x b) :
    angularBodyShrinkPoint x d b q∉sourceRadialCurtain x d := by
  intro hm
  obtain ⟨p,r,hpr,hr1,he⟩ := (sourceRadialCurtain_mem_iff x d _).mp hm
  have hr:0<r:=(capRadialScale_pos x d p).trans_le hpr
  have hz:‖(0:ℝ)‖≤curtainRibbonWidth x d:=by
    simpa only [norm_zero] using (curtainRibbonWidth_pos x d).le
  have he':angularRadialPoint x d p 0 r=
      angularRadialPoint x d q.2.1 ((q.1:ℝ)*b) (capRadialScale x d q.2.1*(q.2.2:ℝ)):=by
    simpa only [angularBodyShrinkPoint,angularRadialPoint,curtainRibbonAmbient_zero,
      SeifertRadialPushIn.ambient] using he
  have hh:=angularRadialPoint_equal x d p q.2.1 0 _ r _ hz
    ((shrinkAngle_bound b q.1).trans hb) hr (angularBodyRadius_mem x d q.2.1 q.2.2).1 he'
  rcases hq with hq|hq
  · exact hq hh.2.2.symm
  · rw [hh.2.1] at hpr
    have hlt:capRadialScale x d q.2.1*(q.2.2:ℝ)<capRadialScale x d q.2.1:=by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hq (capRadialScale_pos x d q.2.1)
    linarith [hh.1]

def angularBodyShrinkSlit (b : ℝ) (hb : ‖b‖≤curtainRibbonWidth x d) :
    C(angularBodyShrinkLocus x b,SourceCapSlit x d) where
  toFun q:=⟨angularBodyShrinkPoint x d b q.val,
    angularBodyShrinkPoint_in_ball x d b q.val,angularBodyShrinkPoint_not_curtain x d b hb q.val q.property⟩
  continuous_toFun:=((angularBodyShrinkPoint_continuous x d b).comp continuous_subtype_val).subtype_mk _

theorem angularBodyShrink_not_locus (b : ℝ) (q : AngularBodyShrinkParameters x)
    (hq : q∉angularBodyShrinkLocus x b) : (q.1:ℝ)*b=0 ∧ q.2.2=1 := by
  have h:=not_or.mp hq
  exact ⟨not_not.mp h.1,Subtype.ext (le_antisymm q.2.2.property.2 (le_of_not_gt h.2))⟩

theorem angularBodyShrinkBall_axis (b : ℝ) (q : AngularBodyShrinkParameters x)
    (hq : q∉angularBodyShrinkLocus x b) :
    angularBodyShrinkBall x d b q=capAxisPointInBall x d q.2.1 := by
  have h:=angularBodyShrink_not_locus x b q hq
  apply Subtype.ext
  change (capRadialScale x d q.2.1*(q.2.2:ℝ))•curtainRibbonAmbient x d (q.2.1,(q.1:ℝ)*b)=_
  rw [h.1,h.2]
  change (capRadialScale x d q.2.1*1)•curtainRibbonAmbient x d (q.2.1,0)=_
  rw [mul_one,curtainRibbonAmbient_zero]
  exact ((sourceCap x d).formula q.2.1).symm

variable (b : ℝ) (hb : ‖b‖≤curtainRibbonWidth x d) (n : ℕ) (e : CapSlitCoverFiber x d n)

def capAngularBodyShrink (q : AngularBodyShrinkParameters x) : CapFilledCarrier x d n := by
  classical
  exact if h:q∈angularBodyShrinkLocus x b then
    capCoverInclusion x d n (capSlitSheet x d n e (angularBodyShrinkSlit x d b hb ⟨q,h⟩))
  else capBranchInclusion x d n q.2.1

theorem capAngularBodyShrink_locus (q : AngularBodyShrinkParameters x)
    (h:q∈angularBodyShrinkLocus x b) :
    capAngularBodyShrink x d b hb n e q=
      capCoverInclusion x d n (capSlitSheet x d n e (angularBodyShrinkSlit x d b hb ⟨q,h⟩)) := dif_pos h

theorem capAngularBodyShrink_projection (q : AngularBodyShrinkParameters x) :
    capBranchedProjection x d n (capAngularBodyShrink x d b hb n e q)=angularBodyShrinkBall x d b q := by
  by_cases h:q∈angularBodyShrinkLocus x b
  · rw [capAngularBodyShrink_locus x d b hb n e q h,capBranchedProjection_cover]
    have hh:=congrFun (capSlitSheet_projection x d n e) (angularBodyShrinkSlit x d b hb ⟨q,h⟩)
    exact congrArg (fun z:SourceCapComplement x d=>z.val) hh
  · rw [capAngularBodyShrink,dif_neg h]
    exact (angularBodyShrinkBall_axis x d b q h).symm

theorem capAngularBodyShrink_continuousOn_locus :
    ContinuousOn (capAngularBodyShrink x d b hb n e) (angularBodyShrinkLocus x b) := by
  rw [continuousOn_iff_continuous_restrict]
  have he:(fun q:angularBodyShrinkLocus x b=>capAngularBodyShrink x d b hb n e q.val)=
      fun q=>capCoverInclusion x d n (capSlitSheet x d n e (angularBodyShrinkSlit x d b hb q)):=by
    funext q
    exact capAngularBodyShrink_locus x d b hb n e q.val q.property
  change Continuous (fun q:angularBodyShrinkLocus x b=>capAngularBodyShrink x d b hb n e q.val)
  rw [he]
  exact (capCoverInclusion_continuous x d n).comp
    ((capSlitSheet x d n e).continuous.comp (angularBodyShrinkSlit x d b hb).continuous)

theorem capAngularBodyShrink_continuous (hn : 0<n) : Continuous (capAngularBodyShrink x d b hb n e) := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases h:q∈angularBodyShrinkLocus x b
  · exact (capAngularBodyShrink_continuousOn_locus x d b hb n e).continuousAt
      ((angularBodyShrinkLocus_open x b).mem_nhds h)
  · change Tendsto (capAngularBodyShrink x d b hb n e) (𝓝 q)
      (𝓝 (capAngularBodyShrink x d b hb n e q))
    rw [capAngularBodyShrink,dif_neg h]
    apply tendsto_axis_of_projection x d n hn q.2.1
    have hc:=(angularBodyShrinkBall x d b).continuous.tendsto q
    rw [angularBodyShrinkBall_axis x d b q h] at hc
    simpa only [capAngularBodyShrink_projection] using hc

def capAngularBodyShrinkMap (hn : 0<n) : C(AngularBodyShrinkParameters x,CapFilledCarrier x d n) :=
  ⟨capAngularBodyShrink x d b hb n e,capAngularBodyShrink_continuous x d b hb n e hn⟩

theorem capAngularBodyShrink_original (p : CapSurface x) (t : I) :
    capAngularBodyShrink x d b hb n e (0,(p,t))=capRadialFilled x d n e (p,t) := by
  by_cases ht:(t:ℝ)<1
  · have h:(0,(p,t))∈angularBodyShrinkLocus x b:=Or.inr ht
    rw [capAngularBodyShrink_locus x d b hb n e _ h,capRadialFilled_interior x d n e _ ht]
    apply congrArg (capCoverInclusion x d n)
    apply congrArg (capSlitSheet x d n e)
    apply Subtype.ext
    change (capRadialScale x d p*(t:ℝ))•curtainRibbonAmbient x d (p,(0:ℝ)*b)=
      (t:ℝ)•(sourceCap x d).map p
    rw [zero_mul,curtainRibbonAmbient_zero,(sourceCap x d).formula]
    change (capRadialScale x d p*(t:ℝ))•SeifertRadialPushIn.ambient (sourceCapSphereEmbedding x d) p=
      (t:ℝ)•(capRadialScale x d p•SeifertRadialPushIn.ambient (sourceCapSphereEmbedding x d) p)
    rw [smul_smul]
    congr 1
    ring
  · have he:t=1:=Subtype.ext (le_antisymm t.property.2 (le_of_not_gt ht))
    subst t
    have h:(0,(p,(1:I)))∉angularBodyShrinkLocus x b:=by
      simp [angularBodyShrinkLocus]
    rw [capAngularBodyShrink,dif_neg h,capRadialFilled_axis]

theorem capAngularBodyShrink_full (hb0 : b≠0) (p : CapSurface x) (t : I) :
    capAngularBodyShrink x d b hb n e (1,(p,t))=
      capCoverInclusion x d n (capSlitSheet x d n e (angularBody x d b hb hb0 (p,t))) := by
  have h:(1,(p,t))∈angularBodyShrinkLocus x b:=Or.inl (by simpa using hb0)
  rw [capAngularBodyShrink_locus x d b hb n e _ h]
  apply congrArg (capCoverInclusion x d n)
  apply congrArg (capSlitSheet x d n e)
  apply Subtype.ext
  change (capRadialScale x d p*(t:ℝ))•curtainRibbonAmbient x d (p,(1:ℝ)*b)=_
  rw [one_mul]
  rfl

theorem capAngularBodyShrink_origin (s : I) (p : CapSurface x) :
    capAngularBodyShrink x d b hb n e (s,(p,0))=capCoverInclusion x d n e.val := by
  have h:(s,(p,(0:I)))∈angularBodyShrinkLocus x b:=Or.inr zero_lt_one
  rw [capAngularBodyShrink_locus x d b hb n e _ h]
  have hz:angularBodyShrinkSlit x d b hb ⟨(s,(p,0)),h⟩=sourceCapSlitOrigin x d:=by
    apply Subtype.ext
    change (capRadialScale x d p*(0:ℝ))•curtainRibbonAmbient x d (p,(s:ℝ)*b)=0
    rw [mul_zero,zero_smul]
  rw [hz,capSlitSheet_base]

#print axioms capAngularBodyShrink_continuous
#print axioms capAngularBodyShrink_original
#print axioms capAngularBodyShrink_full
end KnotHolonomy.ContractRevision20261109.SourceCapAngularBodyShrink
