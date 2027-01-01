import KnotHolonomy.ContractRevision20261109.SourceCapInteriorMembrane
import KnotHolonomy.ContractRevision20261109.SourceCapAngularCone

/-! The literal radial/angular normal box around the same compact interior
core. Its puncture maps into the SAME original ball-minus-cap. Every width
is chosen internally from x,d; neither complement avoidance nor a cover
lift is supplied as an input. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Metric
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapAngularNormalBox
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapNormalCharts SourceActualCapRadialCurtain
open SourceActualCurtainNormalRibbon SourceActualCurtainRibbonInjectivity
open SourceIntrinsicCollarClamp SourceCapInteriorMembrane SourceCapAngularCone

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capAngularBoxWidth : ℝ :=
  min (capInteriorOutwardRadius x d) (min (curtainRibbonWidth x d) (1/4))

theorem capAngularBoxWidth_pos : 0<capAngularBoxWidth x d :=
  lt_min (capInteriorOutwardRadius_pos x d) (lt_min (curtainRibbonWidth_pos x d) (by norm_num))

theorem capAngularBoxWidth_outward : capAngularBoxWidth x d≤capInteriorOutwardRadius x d :=
  min_le_left _ _

theorem capAngularBoxWidth_ribbon : capAngularBoxWidth x d≤curtainRibbonWidth x d :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem capAngularBoxWidth_quarter : capAngularBoxWidth x d≤1/4 :=
  (min_le_right _ _).trans (min_le_right _ _)

def capAngularNormalPoint (p : CapSurface x) (w : ℝ×ℝ) : E4 :=
  angularRadialPoint x d p w.2 (capRadialScale x d p+w.1)

theorem capAngularNormalPoint_continuous :
    Continuous (fun q:CapSurface x×(ℝ×ℝ)=>capAngularNormalPoint x d q.1 q.2) :=
  (((capRadialScale_continuous x d).comp continuous_fst).add continuous_snd.fst).smul
    ((curtainRibbonAmbient_smooth x d).continuous.comp (continuous_fst.prodMk continuous_snd.snd))

theorem capAngularNormalPoint_axis (p : CapSurface x) :
    capAngularNormalPoint x d p 0=(sourceCap x d).map p := by
  change (capRadialScale x d p+0)•curtainRibbonAmbient x d (p,0)=_
  rw [add_zero,curtainRibbonAmbient_zero]
  exact ((sourceCap x d).formula p).symm

theorem capAngularNormalPoint_radius_pos (p : CapSurface x) (w : ℝ×ℝ)
    (hw : ‖w.1‖≤capAngularBoxWidth x d) : 0<capRadialScale x d p+w.1 := by
  have hw':|w.1|≤1/4:=hw.trans (capAngularBoxWidth_quarter x d)
  have hl:-(1/4:ℝ)≤w.1:=(abs_le.mp hw').1
  linarith [(capRadialScale_bounds x d p).1]

theorem capAngularNormalPoint_norm (p : CapSurface x) (w : ℝ×ℝ)
    (hw : ‖w.1‖≤capAngularBoxWidth x d) :
    ‖capAngularNormalPoint x d p w‖=capRadialScale x d p+w.1 :=
  angularRadialPoint_norm x d p w.2 _ (capAngularNormalPoint_radius_pos x d p w hw).le

theorem capAngularNormalPoint_inside (p : CapSurface x) (hp : p∈capClampCore x d)
    (w : ℝ×ℝ) (hw : ‖w.1‖≤capAngularBoxWidth x d) :
    ‖capAngularNormalPoint x d p w‖<1 := by
  rw [capAngularNormalPoint_norm x d p w hw]
  exact capInteriorOutwardRadius_bound x d p hp w.1 (hw.trans (capAngularBoxWidth_outward x d))

theorem capAngularNormalPoint_not_divisor (p : CapSurface x) (w : ℝ×ℝ)
    (hw1 : ‖w.1‖≤capAngularBoxWidth x d)
    (hw2 : ‖w.2‖≤capAngularBoxWidth x d) (hw0 : w≠0) :
    capAngularNormalPoint x d p w∉sourceCapDivisor x d := by
  rintro ⟨q,hq⟩
  have hz:‖(0:ℝ)‖≤curtainRibbonWidth x d:=by
    simpa only [norm_zero] using (curtainRibbonWidth_pos x d).le
  have he:angularRadialPoint x d p w.2 (capRadialScale x d p+w.1)=
      angularRadialPoint x d q 0 (capRadialScale x d q) := by
    rw [←capAngularNormalPoint,angularRadialPoint,curtainRibbonAmbient_zero]
    exact hq.symm.trans ((sourceCap x d).formula q)
  have hh:=angularRadialPoint_equal x d p q w.2 0 _ _
    (hw2.trans (capAngularBoxWidth_ribbon x d)) hz
    (capAngularNormalPoint_radius_pos x d p w hw1) (capRadialScale_pos x d q).le he
  apply hw0
  have h1:w.1=0:=by rw [←hh.2.1] at hh;linarith [hh.1]
  exact Prod.ext h1 hh.2.2

abbrev CapInteriorCore := ↥(capClampCore x d)
abbrev CapAngularPuncturedBox :=
  {w:ℝ×ℝ // ‖w.1‖≤capAngularBoxWidth x d ∧ ‖w.2‖≤capAngularBoxWidth x d ∧ w≠0}

def capAngularNormalBoxMap : C(CapInteriorCore x d×CapAngularPuncturedBox x d,SourceCapComplement x d) where
  toFun q:=⟨⟨capAngularNormalPoint x d q.1.val q.2.val,
    mem_closedBall_zero_iff.mpr (capAngularNormalPoint_inside x d q.1.val q.1.property
      q.2.val q.2.property.1).le⟩,
    capAngularNormalPoint_not_divisor x d q.1.val q.2.val q.2.property.1
      q.2.property.2.1 q.2.property.2.2⟩
  continuous_toFun:=((capAngularNormalPoint_continuous x d).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _ |>.subtype_mk _

theorem capAngularNormalBoxMap_actual (p : CapInteriorCore x d) (w : CapAngularPuncturedBox x d) :
    ((capAngularNormalBoxMap x d (p,w)).val:E4)=
      (capRadialScale x d p.val+w.val.1)•curtainRibbonAmbient x d (p.val,w.val.2) := rfl

#print axioms capAngularNormalPoint_not_divisor
#print axioms capAngularNormalBoxMap_actual
end KnotHolonomy.ContractRevision20261109.SourceCapAngularNormalBox
