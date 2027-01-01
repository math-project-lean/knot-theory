import KnotHolonomy.ContractRevision20261109.SourceCapAngularSphereClass

/-! Actual finite representatives at distinct positive normal radii have
disjoint strips, and strips avoid the other radial bodies. Distinct-offset
bodies can meet only at the SAME original slit-origin point. These are
set-theoretic statements in the same filled cap, before local intersection
numbers or Poincare duality are supplied. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapFinitePieceSeparation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapRadialCurtain SourceCapAngularCone SourceCapAngularMembrane
open SourceCapAngularNormalBox SourceCapInwardAngularSlit SourceCapCircularParameters
open SourceCapAngularBodyShrink SourceCapCircularStripShrink SourceActualCurtainRibbonInjectivity
open SourceActualCapSlitSheets SourceCapBranchedCarrier SourceCapBranchedTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capAngularNormalPoint_equal (p q : CapSurface x)
    (w v : CapAngularPuncturedBox x d)
    (he : capAngularNormalPoint x d p w.val=capAngularNormalPoint x d q v.val) :
    p=q ∧ w.val=v.val := by
  have h:=angularRadialPoint_equal x d p q w.val.2 v.val.2
    (capRadialScale x d p+w.val.1) (capRadialScale x d q+v.val.1)
    (w.property.2.1.trans (capAngularBoxWidth_ribbon x d))
    (v.property.2.1.trans (capAngularBoxWidth_ribbon x d))
    (capAngularNormalPoint_radius_pos x d p w.val w.property.1)
    (capAngularNormalPoint_radius_pos x d q v.val v.property.1).le he
  refine ⟨h.2.1,Prod.ext ?_ h.2.2⟩
  rw [h.2.1] at h
  linarith [h.1]

theorem capOutwardSemicircle_square (a : ℝ) (ha : 0<a)
    (haw : a≤capAngularBoxWidth x d) (t : I) :
    (capOutwardSemicircle x d a ha haw t).val.1^2+
      (capOutwardSemicircle x d a ha haw t).val.2^2=a^2 := by
  rw [capOutwardSemicircle_value]
  change (a*Real.sin (Real.pi*(t:ℝ)))^2+(a*Real.cos (Real.pi*(t:ℝ)))^2=a^2
  calc
    _=a^2*(Real.sin (Real.pi*(t:ℝ))^2+Real.cos (Real.pi*(t:ℝ))^2) := by ring
    _=a^2 := by rw [Real.sin_sq_add_cos_sq,mul_one]

theorem capOutwardPoint_ne_other_radius (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (haw : a≤capAngularBoxWidth x d) (hbw : b≤capAngularBoxWidth x d)
    (hab : a≠b) (p q : CapSurface x) (t u : I) :
    capAngularNormalPoint x d p (capOutwardSemicircle x d a ha haw t).val≠
      capAngularNormalPoint x d q (capOutwardSemicircle x d b hb hbw u).val := by
  intro he
  have h:=(capAngularNormalPoint_equal x d p q _ _ he).2
  have hs:=capOutwardSemicircle_square x d a ha haw t
  rw [h,capOutwardSemicircle_square] at hs
  exact hab (by nlinarith)

theorem capOutwardPoint_body_square (a b : ℝ) (ha : 0<a)
    (haw : a≤capAngularBoxWidth x d) (hb : ‖b‖≤curtainRibbonWidth x d)
    (p q : CapSurface x) (t u : I)
    (he : capAngularNormalPoint x d p (capOutwardSemicircle x d a ha haw t).val=
      angularRadialPoint x d q b (capRadialScale x d q*(u:ℝ))) : a^2=b^2 := by
  let w:=capOutwardSemicircle x d a ha haw t
  have h:=angularRadialPoint_equal x d p q w.val.2 b
    (capRadialScale x d p+w.val.1) (capRadialScale x d q*(u:ℝ))
    (w.property.2.1.trans (capAngularBoxWidth_ribbon x d)) hb
    (capAngularNormalPoint_radius_pos x d p w.val w.property.1)
    (angularBodyRadius_mem x d q u).1 he
  have hfirst:w.val.1=0 := by
    have h0:=capOutwardSemicircle_nonnegative x d a ha haw t
    have hle:=mul_le_mul_of_nonneg_left u.property.2 (capRadialScale_pos x d q).le
    rw [h.2.1] at h
    change 0≤w.val.1 at h0
    linarith [h.1]
  have hs:=capOutwardSemicircle_square x d a ha haw t
  change w.val.1^2+w.val.2^2=a^2 at hs
  rw [hfirst,h.2.2] at hs
  simpa using hs.symm

variable (n : ℕ)

theorem capFiniteStrip_projection (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)
    (e : CapSlitCoverFiber x d n) (t : I) (p : CapInteriorCore x d) :
    (capBranchedProjection x d n (capCircularStripShrink x d a ha haw n e (1,(t,p)))).val=
      capAngularNormalPoint x d p.val (capOutwardSemicircle x d a ha haw t).val := by
  rw [capCircularStripShrink_projection]
  change capAngularNormalPoint x d p.val
    (((1:ℝ)*a)•SourceCapNormalClockHomotopy.normalCirclePair (clockwiseParameter (outerHalfTime t)))=_
  rw [one_mul]
  rfl

theorem capFiniteBody_projection (b : ℝ) (hb : ‖b‖≤curtainRibbonWidth x d)
    (e : CapSlitCoverFiber x d n) (p : CapSurface x) (t : I) :
    (capBranchedProjection x d n (capAngularBodyShrink x d b hb n e (1,(p,t)))).val=
      angularRadialPoint x d p b (capRadialScale x d p*(t:ℝ)) := by
  rw [capAngularBodyShrink_projection]
  change angularRadialPoint x d p ((1:ℝ)*b) (capRadialScale x d p*(t:ℝ))=_
  rw [one_mul]

theorem capFiniteStrips_disjoint (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (haw : a≤capAngularBoxWidth x d) (hbw : b≤capAngularBoxWidth x d)
    (hab : a≠b) (e f : CapSlitCoverFiber x d n)
    (p q : CapInteriorCore x d) (t u : I) :
    capCircularStripShrink x d a ha haw n e (1,(t,p))≠
      capCircularStripShrink x d b hb hbw n f (1,(u,q)) := by
  intro he
  have hp:=congrArg (fun y:CapFilledCarrier x d n=>(capBranchedProjection x d n y).val) he
  rw [capFiniteStrip_projection,capFiniteStrip_projection] at hp
  exact capOutwardPoint_ne_other_radius x d a b ha hb haw hbw hab p.val q.val t u hp

theorem capFiniteStrip_ne_body (a b : ℝ) (ha : 0<a)
    (haw : a≤capAngularBoxWidth x d) (hb : ‖b‖≤curtainRibbonWidth x d)
    (hab : a^2≠b^2) (e f : CapSlitCoverFiber x d n)
    (p : CapInteriorCore x d) (q : CapSurface x) (t u : I) :
    capCircularStripShrink x d a ha haw n e (1,(t,p))≠
      capAngularBodyShrink x d b hb n f (1,(q,u)) := by
  intro he
  have hp:=congrArg (fun y:CapFilledCarrier x d n=>(capBranchedProjection x d n y).val) he
  rw [capFiniteStrip_projection,capFiniteBody_projection] at hp
  exact hab (capOutwardPoint_body_square x d a b ha haw hb p.val q t u hp)

theorem capFiniteBodies_eq_iff_origin (b c : ℝ)
    (hb : ‖b‖≤curtainRibbonWidth x d) (hc : ‖c‖≤curtainRibbonWidth x d)
    (hbc : b≠c) (e f : CapSlitCoverFiber x d n)
    (p q : CapSurface x) (t u : I) :
    capAngularBodyShrink x d b hb n e (1,(p,t))=
      capAngularBodyShrink x d c hc n f (1,(q,u)) ↔ t=0 ∧ u=0 ∧ e=f := by
  constructor
  · intro he
    have hp:=congrArg (fun y:CapFilledCarrier x d n=>(capBranchedProjection x d n y).val) he
    rw [capFiniteBody_projection,capFiniteBody_projection] at hp
    have hh:=angularRadialPoint_distinct_offsets x d p q b c _ _ hb hc hbc
      (angularBodyRadius_mem x d p t).1 (angularBodyRadius_mem x d q u).1 hp
    have ht:t=0:=Subtype.ext ((mul_eq_zero.mp hh.1).resolve_left (capRadialScale_pos x d p).ne')
    have hu:u=0:=Subtype.ext ((mul_eq_zero.mp hh.2).resolve_left (capRadialScale_pos x d q).ne')
    refine ⟨ht,hu,?_⟩
    subst t;subst u
    rw [capAngularBodyShrink_origin,capAngularBodyShrink_origin] at he
    exact Subtype.ext (capCoverInclusion_injective x d n he)
  · rintro ⟨rfl,rfl,rfl⟩
    rw [capAngularBodyShrink_origin,capAngularBodyShrink_origin]

#print axioms capFiniteStrips_disjoint
#print axioms capFiniteStrip_ne_body
#print axioms capFiniteBodies_eq_iff_origin
end KnotHolonomy.ContractRevision20261109.SourceCapFinitePieceSeparation
