import KnotHolonomy.ContractRevision20261109.SourceCapCircularStripShrink
import KnotHolonomy.ContractRevision20261109.SourceCapAngularBodyShrink

/-! The shrinking outward strip joins the two SAME shrinking angular
bodies, with the actual terminal sheet already proved by monodromy.
All endpoint identities include amplitude zero on the original axis. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapAngularShrinkEnds
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapAngularNormalBox SourceCapCircularParameters SourceCapInwardAngularSlit
open SourceCapCircularStripLift SourceCapCircularJointLift SourceCapCircularStripShrink
open SourceCapAngularCone SourceCapAngularMembrane SourceCapAngularBodyShrink
open SourceActualCapSlitContraction SourceActualCapSlitSheets SourceActualCapCyclicCover
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapRadialFilledExtension
open SourceActualCapRadialCurtain SourceActualCurtainNormalRibbon SourceActualCurtainRibbonInjectivity
open SourceCapClockwiseDeck

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capCircularStartSlit_angular (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)
    (p : CapInteriorCore x d) :
    (capCircularStartSlit x d a ha haw p).val=
      angularRadialPoint x d p.val a (capRadialScale x d p.val) := by
  change capAngularNormalPoint x d p.val
    (a•SourceCapNormalClockHomotopy.normalCirclePair (clockwiseParameter (innerHalfTime 1)))=_
  rw [clockwiseParameter_inner]
  norm_num [capAngularNormalPoint]

theorem capCircularEndSlit_angular (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)
    (p : CapInteriorCore x d) :
    (capCircularEndSlit x d a ha haw p).val=
      angularRadialPoint x d p.val (-a) (capRadialScale x d p.val) := by
  change capAngularNormalPoint x d p.val
    (a•SourceCapNormalClockHomotopy.normalCirclePair (clockwiseParameter (innerHalfTime 0)))=_
  rw [clockwiseParameter_inner]
  norm_num [capAngularNormalPoint]

theorem positiveAngular_ribbon (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d) :
    ‖a‖≤curtainRibbonWidth x d := by
  rw [Real.norm_of_nonneg ha.le]
  exact haw.trans (capAngularBoxWidth_ribbon x d)

theorem negativeAngular_ribbon (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d) :
    ‖-a‖≤curtainRibbonWidth x d := by
  rw [norm_neg]
  exact positiveAngular_ribbon x d a ha haw

theorem capAngularBodyShrink_scaled (b : ℝ) (hb : ‖b‖≤curtainRibbonWidth x d) (hb0 : b≠0)
    (n : ℕ) (e : CapSlitCoverFiber x d n) (s : I) (hs : 0<(s:ℝ))
    (p : CapSurface x) (t : I) :
    capAngularBodyShrink x d b hb n e (s,(p,t))=
      capCoverInclusion x d n (capSlitSheet x d n e
        (angularBody x d ((s:ℝ)*b) ((shrinkAngle_bound b s).trans hb)
          (mul_ne_zero hs.ne' hb0) (p,t))) := by
  have h:(s,(p,t))∈angularBodyShrinkLocus x b:=Or.inl (mul_ne_zero hs.ne' hb0)
  rw [capAngularBodyShrink_locus x d b hb n e _ h]
  apply congrArg (capCoverInclusion x d n)
  apply congrArg (capSlitSheet x d n e)
  apply Subtype.ext
  rfl

variable (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)
variable (n : ℕ) (e : CapSlitCoverFiber x d n)

theorem capCircularStripShrink_initial (s : I) (p : CapInteriorCore x d) :
    capCircularStripShrink x d a ha haw n e (s,(0,p))=
      capAngularBodyShrink x d a (positiveAngular_ribbon x d a ha haw) n e (s,(p.val,1)) := by
  by_cases hs:0<(s:ℝ)
  · have h:(s,(0,p))∈capCircularShrinkLocus x d:=hs
    rw [capCircularStripShrink_positive x d a ha haw n e _ h]
    rw [capAngularBodyShrink_scaled x d a (positiveAngular_ribbon x d a ha haw) ha.ne' n e s hs]
    apply congrArg (capCoverInclusion x d n)
    rw [show capCircularJointLift x d n e
        (capCircularShrinkPositiveParameters x d a ha haw ⟨(s,(0,p)),h⟩)=
      capCircularStripLift x d ((s:ℝ)*a) (mul_pos hs ha)
        ((circularShrinkAmplitude_bound a ha.le s).trans haw) n e (0,p) from
      capCircularJointLift_fixed x d n e
        ⟨(s:ℝ)*a,mul_pos hs ha,(circularShrinkAmplitude_bound a ha.le s).trans haw⟩ 0 p]
    rw [capCircularStripLift_zero]
    apply congrArg (capSlitSheet x d n e)
    apply Subtype.ext
    rw [capCircularStartSlit_angular,angularBody_actual]
    change angularRadialPoint x d p.val ((s:ℝ)*a) (capRadialScale x d p.val)=
      (capRadialScale x d p.val*1)•curtainRibbonAmbient x d (p.val,(s:ℝ)*a)
    rw [mul_one]
    rfl
  · have he:s=0:=Subtype.ext (le_antisymm (le_of_not_gt hs) s.property.1)
    subst s
    rw [capCircularStripShrink_zero,capAngularBodyShrink_original,capRadialFilled_axis]

theorem capCircularStripShrink_terminal (s : I) (p : CapInteriorCore x d) :
    capCircularStripShrink x d a ha haw n e (s,(1,p))=
      capAngularBodyShrink x d (-a) (negativeAngular_ribbon x d a ha haw) n
        (capClockwiseSlitIndex x d n e) (s,(p.val,1)) := by
  by_cases hs:0<(s:ℝ)
  · have h:(s,(1,p))∈capCircularShrinkLocus x d:=hs
    rw [capCircularStripShrink_positive x d a ha haw n e _ h]
    rw [capAngularBodyShrink_scaled x d (-a) (negativeAngular_ribbon x d a ha haw)
      (neg_ne_zero.mpr ha.ne') n (capClockwiseSlitIndex x d n e) s hs]
    apply congrArg (capCoverInclusion x d n)
    rw [show capCircularJointLift x d n e
        (capCircularShrinkPositiveParameters x d a ha haw ⟨(s,(1,p)),h⟩)=
      capCircularStripLift x d ((s:ℝ)*a) (mul_pos hs ha)
        ((circularShrinkAmplitude_bound a ha.le s).trans haw) n e (1,p) from
      capCircularJointLift_fixed x d n e
        ⟨(s:ℝ)*a,mul_pos hs ha,(circularShrinkAmplitude_bound a ha.le s).trans haw⟩ 1 p]
    rw [capCircularStripLift_one]
    apply congrArg (capSlitSheet x d n (capClockwiseSlitIndex x d n e))
    apply Subtype.ext
    rw [capCircularEndSlit_angular,angularBody_actual]
    change angularRadialPoint x d p.val (-((s:ℝ)*a)) (capRadialScale x d p.val)=
      (capRadialScale x d p.val*1)•curtainRibbonAmbient x d (p.val,(s:ℝ)*(-a))
    rw [mul_one,mul_neg]
    rfl
  · have he:s=0:=Subtype.ext (le_antisymm (le_of_not_gt hs) s.property.1)
    subst s
    rw [capCircularStripShrink_zero,capAngularBodyShrink_original,capRadialFilled_axis]

#print axioms capCircularStripShrink_initial
#print axioms capCircularStripShrink_terminal
end KnotHolonomy.ContractRevision20261109.SourceCapAngularShrinkEnds
