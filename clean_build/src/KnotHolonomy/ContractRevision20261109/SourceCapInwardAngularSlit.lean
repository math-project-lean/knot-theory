import KnotHolonomy.ContractRevision20261109.SourceCapCircularParameters

/-! The inward half of the literal circular normal path is in the SAME
entire-curtain slit. This uses global ribbon injectivity and the original
curtain inequality; removing only the branch divisor is not substituted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Metric
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapInwardAngularSlit
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapNormalCharts SourceActualCapRadialCurtain SourceActualCapSlitContraction
open SourceActualCurtainNormalRibbon SourceActualCurtainRibbonInjectivity
open SourceCapInteriorMembrane SourceCapAngularCone SourceCapAngularNormalBox
open SourceCapNormalClockHomotopy SourceCapFiniteAngularCircle SourceCapCircularParameters

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capAngularNormalPoint_not_curtain_of_nonpositive
    (p : CapSurface x) (w : ℝ×ℝ)
    (hw1 : ‖w.1‖≤capAngularBoxWidth x d)
    (hw2 : ‖w.2‖≤capAngularBoxWidth x d) (hw0 : w≠0) (hw : w.1≤0) :
    capAngularNormalPoint x d p w∉sourceRadialCurtain x d := by
  intro hm
  obtain ⟨q,r,hqr,hr1,he⟩ := (sourceRadialCurtain_mem_iff x d _).mp hm
  have hr : 0<r := (capRadialScale_pos x d q).trans_le hqr
  have hz : ‖(0:ℝ)‖≤curtainRibbonWidth x d := by
    simpa only [norm_zero] using (curtainRibbonWidth_pos x d).le
  have he' : angularRadialPoint x d q 0 r=
      angularRadialPoint x d p w.2 (capRadialScale x d p+w.1) := by
    simpa only [angularRadialPoint,curtainRibbonAmbient_zero,SeifertRadialPushIn.ambient,
      capAngularNormalPoint] using he
  have hh:=angularRadialPoint_equal x d q p 0 w.2 r _ hz
    (hw2.trans (capAngularBoxWidth_ribbon x d)) hr
    (capAngularNormalPoint_radius_pos x d p w hw1).le he'
  have hfirst : w.1=0 := by
    rw [hh.2.1] at hqr
    linarith [hh.1]
  exact hw0 (Prod.ext hfirst hh.2.2.symm)

def capOutwardSemicircle (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d) :
    C(I,CapAngularPuncturedBox x d) :=
  (capAngularBoxCircle x d a ha haw).comp (clockwiseParameter.comp outerHalfTime)

def capInwardSemicircle (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d) :
    C(I,CapAngularPuncturedBox x d) :=
  (capAngularBoxCircle x d a ha haw).comp (clockwiseParameter.comp innerHalfTime)

theorem capOutwardSemicircle_value (a : ℝ) (ha : 0<a)
    (haw : a≤capAngularBoxWidth x d) (s : I) :
    (capOutwardSemicircle x d a ha haw s).val=
      (a*Real.sin (Real.pi*(s:ℝ)),a*Real.cos (Real.pi*(s:ℝ))) := by
  change a•normalCirclePair (clockwiseParameter (outerHalfTime s))=_
  rw [clockwiseParameter_outer]
  rfl

theorem capInwardSemicircle_value (a : ℝ) (ha : 0<a)
    (haw : a≤capAngularBoxWidth x d) (s : I) :
    (capInwardSemicircle x d a ha haw s).val=
      (-a*Real.sin (Real.pi*(s:ℝ)),-a*Real.cos (Real.pi*(s:ℝ))) := by
  change a•normalCirclePair (clockwiseParameter (innerHalfTime s))=_
  rw [clockwiseParameter_inner]
  ext <;> simp

theorem capOutwardSemicircle_nonnegative (a : ℝ) (ha : 0<a)
    (haw : a≤capAngularBoxWidth x d) (s : I) :
    0≤(capOutwardSemicircle x d a ha haw s).val.1 :=
  mul_nonneg ha.le (clockwiseParameter_outer_nonnegative s)

theorem capInwardSemicircle_nonpositive (a : ℝ) (ha : 0<a)
    (haw : a≤capAngularBoxWidth x d) (s : I) :
    (capInwardSemicircle x d a ha haw s).val.1≤0 :=
  mul_nonpos_of_nonneg_of_nonpos ha.le (clockwiseParameter_inner_nonpositive s)

def capCircularOutwardStrip (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d) :
    C(I×CapInteriorCore x d,SourceCapComplement x d) :=
  (capAngularNormalBoxMap x d).comp
    ⟨fun q=>(q.2,capOutwardSemicircle x d a ha haw q.1),
      continuous_snd.prodMk ((capOutwardSemicircle x d a ha haw).continuous.comp continuous_fst)⟩

def capCircularInwardSlit (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d) :
    C(I×CapInteriorCore x d,SourceCapSlit x d) where
  toFun q:=⟨capAngularNormalPoint x d q.2.val (capInwardSemicircle x d a ha haw q.1).val,
    ⟨mem_closedBall_zero_iff.mpr (capAngularNormalPoint_inside x d q.2.val q.2.property _
        (capInwardSemicircle x d a ha haw q.1).property.1).le,
      capAngularNormalPoint_not_curtain_of_nonpositive x d q.2.val _
        (capInwardSemicircle x d a ha haw q.1).property.1
        (capInwardSemicircle x d a ha haw q.1).property.2.1
        (capInwardSemicircle x d a ha haw q.1).property.2.2
        (capInwardSemicircle_nonpositive x d a ha haw q.1)⟩⟩
  continuous_toFun:=((capAngularNormalPoint_continuous x d).comp
    ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp ((capInwardSemicircle x d a ha haw).continuous.comp
        continuous_fst)))).subtype_mk _

theorem capCircularInwardSlit_value (a : ℝ) (ha : 0<a)
    (haw : a≤capAngularBoxWidth x d) (s : I) (p : CapInteriorCore x d) :
    (capCircularInwardSlit x d a ha haw (s,p)).val=
      capAngularNormalPoint x d p.val (a•normalCirclePair (clockwiseParameter (innerHalfTime s))) := rfl

theorem capCircularOutwardStrip_value (a : ℝ) (ha : 0<a)
    (haw : a≤capAngularBoxWidth x d) (s : I) (p : CapInteriorCore x d) :
    ((capCircularOutwardStrip x d a ha haw (s,p)).val:E4)=
      capAngularNormalPoint x d p.val (a•normalCirclePair (clockwiseParameter (outerHalfTime s))) := rfl

#print axioms capAngularNormalPoint_not_curtain_of_nonpositive
#print axioms capCircularInwardSlit
end KnotHolonomy.ContractRevision20261109.SourceCapInwardAngularSlit
