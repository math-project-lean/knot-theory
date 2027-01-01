import KnotHolonomy.ContractRevision20261109.SourceCapCircularJointLift

/-! Shrink the actual lifted outward semicircle to its SAME branch point.
All parameters vary jointly, including the cap point. The extension uses
the original native-radius axis-limit theorem, not a power-map smoothing. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Metric
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapCircularStripShrink
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapNormalCharts SourceCapAngularNormalBox SourceCapNormalClockHomotopy
open SourceCapAngularPhaseHomotopy SourceCapCircularParameters SourceCapCircularJointLift
open SourceCapCircularStripLift SourceActualCapSlitSheets SourceActualCapCyclicCover
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledAxisLimit
open SeifertRadialPushIn (ClosedBall4)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev CapCircularShrinkParameters := I×(I×CapInteriorCore x d)

def circularShrinkNormal (a : ℝ) (s t : I) : ℝ×ℝ :=
  ((s:ℝ)*a)•normalCirclePair (clockwiseParameter (outerHalfTime t))

theorem circularShrinkAmplitude_bound (a : ℝ) (ha : 0≤a) (s : I) : (s:ℝ)*a≤a :=
  mul_le_of_le_one_left ha s.property.2

theorem circularShrinkNormal_bound (a : ℝ) (ha : 0≤a) (s t : I) :
    ‖circularShrinkNormal a s t‖≤a := by
  rw [circularShrinkNormal,norm_smul,Real.norm_of_nonneg (mul_nonneg s.property.1 ha)]
  exact (mul_le_of_le_one_right (mul_nonneg s.property.1 ha)
    (normalCirclePair_norm_le_one _)).trans (circularShrinkAmplitude_bound a ha s)

def capCircularShrinkPoint (a : ℝ) (q : CapCircularShrinkParameters x d) : E4 :=
  capAngularNormalPoint x d q.2.2.val (circularShrinkNormal a q.1 q.2.1)

theorem capCircularShrinkPoint_continuous (a : ℝ) : Continuous (capCircularShrinkPoint x d a) :=
  (capAngularNormalPoint_continuous x d).comp
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).prodMk
      (((continuous_subtype_val.comp continuous_fst).mul continuous_const).smul
        (normalCirclePair_continuous.comp (clockwiseParameter.continuous.comp
          (outerHalfTime.continuous.comp (continuous_fst.comp continuous_snd))))))

variable (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)

include ha haw in
theorem capCircularShrinkPoint_in_ball (q : CapCircularShrinkParameters x d) :
    capCircularShrinkPoint x d a q∈closedBall (0:E4) 1 := by
  apply mem_closedBall_zero_iff.mpr
  apply (capAngularNormalPoint_inside x d q.2.2.val q.2.2.property _ _).le
  exact (norm_fst_le _).trans ((circularShrinkNormal_bound a ha.le q.1 q.2.1).trans haw)

def capCircularShrinkBall : C(CapCircularShrinkParameters x d,ClosedBall4) where
  toFun q:=⟨capCircularShrinkPoint x d a q,capCircularShrinkPoint_in_ball x d a ha haw q⟩
  continuous_toFun:=(capCircularShrinkPoint_continuous x d a).subtype_mk _

def capCircularShrinkLocus : Set (CapCircularShrinkParameters x d) := {q | 0<(q.1:ℝ)}

theorem capCircularShrinkLocus_open : IsOpen (capCircularShrinkLocus x d) :=
  isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)

def capCircularShrinkPositiveParameters :
    C(capCircularShrinkLocus x d,I×(CapPositiveAngularAmplitude x d×CapInteriorCore x d)) where
  toFun q:=(q.val.2.1,(⟨(q.val.1:ℝ)*a,mul_pos q.property ha,
    (circularShrinkAmplitude_bound a ha.le q.val.1).trans haw⟩,q.val.2.2))
  continuous_toFun:=(continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
    ((((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).mul
        continuous_const).subtype_mk _).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))

variable (n : ℕ) (e : CapSlitCoverFiber x d n)

def capCircularStripShrink (q : CapCircularShrinkParameters x d) : CapFilledCarrier x d n := by
  classical
  exact if h:q∈capCircularShrinkLocus x d then
    capCoverInclusion x d n (capCircularJointLift x d n e
      (capCircularShrinkPositiveParameters x d a ha haw ⟨q,h⟩))
  else capBranchInclusion x d n q.2.2.val

theorem capCircularStripShrink_positive (q : CapCircularShrinkParameters x d)
    (h:q∈capCircularShrinkLocus x d) :
    capCircularStripShrink x d a ha haw n e q=
      capCoverInclusion x d n (capCircularJointLift x d n e
        (capCircularShrinkPositiveParameters x d a ha haw ⟨q,h⟩)) := dif_pos h

theorem capCircularStripShrink_zero (t : I) (p : CapInteriorCore x d) :
    capCircularStripShrink x d a ha haw n e (0,(t,p))=capBranchInclusion x d n p.val := by
  exact dif_neg (show ¬(0,(t,p))∈capCircularShrinkLocus x d from lt_irrefl (0:ℝ))

theorem capCircularShrinkBall_zero (t : I) (p : CapInteriorCore x d) :
    capCircularShrinkBall x d a ha haw (0,(t,p))=capAxisPointInBall x d p.val := by
  apply Subtype.ext
  change capAngularNormalPoint x d p.val ((0*a)•normalCirclePair _)=_
  rw [zero_mul,zero_smul,capAngularNormalPoint_axis]
  rfl

theorem capCircularStripShrink_projection (q : CapCircularShrinkParameters x d) :
    capBranchedProjection x d n (capCircularStripShrink x d a ha haw n e q)=
      capCircularShrinkBall x d a ha haw q := by
  by_cases h:q∈capCircularShrinkLocus x d
  · rw [capCircularStripShrink_positive x d a ha haw n e q h,capBranchedProjection_cover]
    have hh:=capCircularJointLift_projection x d n e
      (capCircularShrinkPositiveParameters x d a ha haw ⟨q,h⟩)
    exact congrArg (fun z:SourceCapComplement x d=>z.val) hh
  · have hs:q.1=0:=Subtype.ext (le_antisymm (le_of_not_gt h) q.1.property.1)
    rcases q with ⟨s,t,p⟩
    dsimp only at hs
    subst s
    rw [capCircularStripShrink_zero,capCircularShrinkBall_zero]
    rfl

theorem capCircularStripShrink_continuousOn_positive :
    ContinuousOn (capCircularStripShrink x d a ha haw n e) (capCircularShrinkLocus x d) := by
  rw [continuousOn_iff_continuous_restrict]
  have he:(fun q:capCircularShrinkLocus x d=>capCircularStripShrink x d a ha haw n e q.val)=
      fun q=>capCoverInclusion x d n (capCircularJointLift x d n e
        (capCircularShrinkPositiveParameters x d a ha haw q)):=by
    funext q
    exact capCircularStripShrink_positive x d a ha haw n e q.val q.property
  change Continuous (fun q:capCircularShrinkLocus x d=>capCircularStripShrink x d a ha haw n e q.val)
  rw [he]
  exact (capCoverInclusion_continuous x d n).comp
    ((capCircularJointLift x d n e).continuous.comp
      (capCircularShrinkPositiveParameters x d a ha haw).continuous)

theorem capCircularStripShrink_continuous (hn : 0<n) :
    Continuous (capCircularStripShrink x d a ha haw n e) := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases h:q∈capCircularShrinkLocus x d
  · exact (capCircularStripShrink_continuousOn_positive x d a ha haw n e).continuousAt
      ((capCircularShrinkLocus_open x d).mem_nhds h)
  · have hs:q.1=0:=Subtype.ext (le_antisymm (le_of_not_gt h) q.1.property.1)
    have hq:capCircularStripShrink x d a ha haw n e q=capBranchInclusion x d n q.2.2.val:=by
      unfold capCircularStripShrink
      rw [dif_neg h]
    change Tendsto (capCircularStripShrink x d a ha haw n e) (𝓝 q)
      (𝓝 (capCircularStripShrink x d a ha haw n e q))
    rw [hq]
    apply tendsto_axis_of_projection x d n hn q.2.2.val
    have hc:=(capCircularShrinkBall x d a ha haw).continuous.tendsto q
    have hv:capCircularShrinkBall x d a ha haw q=capAxisPointInBall x d q.2.2.val:=by
      rcases q with ⟨s,t,p⟩
      dsimp only at hs
      subst s
      exact capCircularShrinkBall_zero x d a ha haw t p
    rw [hv] at hc
    simpa only [capCircularStripShrink_projection] using hc

def capCircularStripShrinkMap (hn : 0<n) :
    C(CapCircularShrinkParameters x d,CapFilledCarrier x d n) :=
  ⟨capCircularStripShrink x d a ha haw n e,capCircularStripShrink_continuous x d a ha haw n e hn⟩

theorem capCircularStripShrink_full (t : I) (p : CapInteriorCore x d) :
    capCircularStripShrink x d a ha haw n e (1,(t,p))=
      capCoverInclusion x d n (capCircularStripLift x d a ha haw n e (t,p)) := by
  have hm:(1,(t,p))∈capCircularShrinkLocus x d:=by
    change (0:ℝ)<1
    exact zero_lt_one
  rw [capCircularStripShrink_positive x d a ha haw n e _ hm]
  apply congrArg (capCoverInclusion x d n)
  have he:capCircularShrinkPositiveParameters x d a ha haw ⟨(1,(t,p)),hm⟩=
      (t,(⟨a,ha,haw⟩,p)):=by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · apply Subtype.ext
        change (1:ℝ)*a=a
        exact one_mul a
      · rfl
  rw [he]
  exact capCircularJointLift_fixed x d n e ⟨a,ha,haw⟩ t p

#print axioms capCircularStripShrink_continuous
#print axioms capCircularStripShrink_projection
#print axioms capCircularStripShrink_full
end KnotHolonomy.ContractRevision20261109.SourceCapCircularStripShrink
