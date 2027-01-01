import KnotHolonomy.ContractRevision20261109.SourceCapAngularShrinkEnds
import MP05981CurrentSphereCylinder

/-! One actual jointly continuous family of cylinders in the SAME filled
cap: positive angular body, the lifted outward semicircle, reversed
negative body. Its two poles are the original slit origins e and tau^(-k)e.
The amplitude-zero member contains the original two radial bodies and a
constant pause on the branch surface. No intersection pairing is supplied. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05981.CurrentAngularFamily
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapAngularNormalBox SourceCapAngularBodyShrink SourceCapAngularShrinkEnds
open SourceCapCircularStripShrink SourceCapCircularStripLift SourceCapClockwiseDeck
open SourceActualCapSlitSheets SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapRadialFilledExtension SourceActualCurtainNormalRibbon SourceActualCurtainRibbonInjectivity

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n)

def capAngularFamilyBody (b : ℝ) (hb : ‖b‖≤curtainRibbonWidth x d)
    (L : C(Circle,CapInteriorCore x d)) : C(I×(I×Circle),CapFilledCarrier x d n) :=
  (capAngularBodyShrinkMap x d b hb n e hn).comp
    ⟨fun q=>(q.2.1,((L q.2.2).val,q.1)),
      (continuous_fst.comp continuous_snd).prodMk
        ((continuous_subtype_val.comp (L.continuous.comp
          (continuous_snd.comp continuous_snd))).prodMk continuous_fst)⟩

theorem capAngularFamilyBody_apply (b : ℝ) (hb : ‖b‖≤curtainRibbonWidth x d)
    (L : C(Circle,CapInteriorCore x d)) (t s : I) (z : Circle) :
    capAngularFamilyBody x d n hn e b hb L (t,(s,z))=
      capAngularBodyShrink x d b hb n e (s,((L z).val,t)) := rfl

def capAngularFamilyTip (b : ℝ) (hb : ‖b‖≤curtainRibbonWidth x d)
    (L : C(Circle,CapInteriorCore x d)) : C(I×Circle,CapFilledCarrier x d n) :=
  (capAngularFamilyBody x d n hn e b hb L).curry 1

def capAngularFamilyBodyPath (b : ℝ) (hb : ‖b‖≤curtainRibbonWidth x d)
    (L : C(Circle,CapInteriorCore x d)) :
    Path (ContinuousMap.const (I×Circle) (capCoverInclusion x d n e.val))
      (capAngularFamilyTip x d n hn e b hb L) where
  toFun := (capAngularFamilyBody x d n hn e b hb L).curry
  continuous_toFun := (capAngularFamilyBody x d n hn e b hb L).curry.continuous
  source' := by
    ext q
    exact capAngularBodyShrink_origin x d b hb n e q.1 (L q.2).val
  target' := rfl

theorem capAngularFamilyBody_zeroAmplitude (b : ℝ) (hb : ‖b‖≤curtainRibbonWidth x d)
    (L : C(Circle,CapInteriorCore x d)) (t : I) (z : Circle) :
    capAngularFamilyBody x d n hn e b hb L (t,(0,z))=
      capRadialFilled x d n e ((L z).val,t) :=
  capAngularBodyShrink_original x d b hb n e (L z).val t

variable (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)

def capAngularFamilyStrip (L : C(Circle,CapInteriorCore x d)) :
    C(I×(I×Circle),CapFilledCarrier x d n) :=
  (capCircularStripShrinkMap x d a ha haw n e hn).comp
    ⟨fun q=>(q.2.1,(q.1,L q.2.2)),
      (continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.prodMk (L.continuous.comp (continuous_snd.comp continuous_snd)))⟩

theorem capAngularFamilyStrip_apply (L : C(Circle,CapInteriorCore x d))
    (t s : I) (z : Circle) :
    capAngularFamilyStrip x d n hn e a ha haw L (t,(s,z))=
      capCircularStripShrink x d a ha haw n e (s,(t,L z)) := rfl

def capAngularFamilyStripPath (L : C(Circle,CapInteriorCore x d)) :
    Path (capAngularFamilyTip x d n hn e a (positiveAngular_ribbon x d a ha haw) L)
      (capAngularFamilyTip x d n hn (capClockwiseSlitIndex x d n e)
        (-a) (negativeAngular_ribbon x d a ha haw) L) where
  toFun := (capAngularFamilyStrip x d n hn e a ha haw L).curry
  continuous_toFun := (capAngularFamilyStrip x d n hn e a ha haw L).curry.continuous
  source' := by
    ext q
    exact capCircularStripShrink_initial x d a ha haw n e q.1 (L q.2)
  target' := by
    ext q
    exact capCircularStripShrink_terminal x d a ha haw n e q.1 (L q.2)

theorem capAngularFamilyStrip_zeroAmplitude (L : C(Circle,CapInteriorCore x d))
    (t : I) (z : Circle) :
    capAngularFamilyStrip x d n hn e a ha haw L (t,(0,z))=
      capBranchInclusion x d n (L z).val :=
  capCircularStripShrink_zero x d a ha haw n e t (L z)

def capAngularFamilyJoinedPath (L : C(Circle,CapInteriorCore x d)) :
    Path (ContinuousMap.const (I×Circle) (capCoverInclusion x d n e.val))
      (ContinuousMap.const (I×Circle)
        (capCoverInclusion x d n (capClockwiseSlitIndex x d n e).val)) :=
  (capAngularFamilyBodyPath x d n hn e a (positiveAngular_ribbon x d a ha haw) L).trans
    ((capAngularFamilyStripPath x d n hn e a ha haw L).trans
      (capAngularFamilyBodyPath x d n hn (capClockwiseSlitIndex x d n e)
        (-a) (negativeAngular_ribbon x d a ha haw) L).symm)

def capAngularCylinderFamily (L : C(Circle,CapInteriorCore x d)) :
    C(I×(I×Circle),CapFilledCarrier x d n) :=
  (capAngularFamilyJoinedPath x d n hn e a ha haw L).toContinuousMap.uncurry.comp
    ⟨fun q=>(q.2.1,(q.1,q.2.2)),
      (continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))⟩

theorem capAngularCylinderFamily_apply (L : C(Circle,CapInteriorCore x d))
    (s t : I) (z : Circle) :
    capAngularCylinderFamily x d n hn e a ha haw L (s,(t,z))=
      capAngularFamilyJoinedPath x d n hn e a ha haw L t (s,z) := rfl

theorem capAngularCylinderFamily_zero (L : C(Circle,CapInteriorCore x d))
    (s : I) (z : Circle) :
    capAngularCylinderFamily x d n hn e a ha haw L (s,(0,z))=
      capCoverInclusion x d n e.val := by
  rw [capAngularCylinderFamily_apply,Path.source]
  rfl

theorem capAngularCylinderFamily_one (L : C(Circle,CapInteriorCore x d))
    (s : I) (z : Circle) :
    capAngularCylinderFamily x d n hn e a ha haw L (s,(1,z))=
      capCoverInclusion x d n (capClockwiseSlitIndex x d n e).val := by
  rw [capAngularCylinderFamily_apply,Path.target]
  rfl

def capAngularSphereHomotopy (L : C(Circle,CapInteriorCore x d)) :=
  CurrentCylinder.cylinderSphereHomotopy
    (capAngularCylinderFamily x d n hn e a ha haw L)
    (capCoverInclusion x d n e.val)
    (capCoverInclusion x d n (capClockwiseSlitIndex x d n e).val)
    (capAngularCylinderFamily_zero x d n hn e a ha haw L)
    (capAngularCylinderFamily_one x d n hn e a ha haw L)

#print axioms capAngularFamilyJoinedPath
#print axioms capAngularSphereHomotopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05981.CurrentAngularFamily
