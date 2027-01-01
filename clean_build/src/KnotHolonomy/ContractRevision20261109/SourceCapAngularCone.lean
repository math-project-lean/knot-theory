import KnotHolonomy.ContractRevision20261109.SourceActualCurtainRibbonInjectivity
import KnotHolonomy.ContractRevision20261109.SourceActualCapRadialMembrane

/-! Literal angular push-offs and radial cones in the SAME SOURCE ball.
Every nonzero sufficiently small angular offset has its whole cone in the
original slit. Distinct offsets cannot meet off the actual origin. This is
the geometric exclusion needed when adjoining radial annuli; no intersection
number or relative Poincare duality is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Metric
open scoped unitInterval

namespace KnotHolonomy.ContractRevision20261109.SourceCapAngularCone
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapNormalCharts SourceActualCapRadialCurtain SourceActualCapSlitContraction
open SourceActualCurtainNormalRibbon SourceActualCurtainRibbonInjectivity

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def angularRadialPoint (p : CapSurface x) (b r : ℝ) : E4 :=
  r • curtainRibbonAmbient x d (p,b)

theorem angularRadialPoint_norm (p : CapSurface x) (b r : ℝ) (hr : 0≤r) :
    ‖angularRadialPoint x d p b r‖=r := by
  rw [angularRadialPoint,norm_smul,Real.norm_of_nonneg hr,
    curtainRibbonAmbient_norm,mul_one]

theorem angularRadialPoint_zero (p : CapSurface x) (b : ℝ) :
    angularRadialPoint x d p b 0=0 := zero_smul _ _

theorem angularRadialPoint_eq_zero_iff (p : CapSurface x) (b r : ℝ) (hr : 0≤r) :
    angularRadialPoint x d p b r=0 ↔ r=0 := by
  constructor
  · intro h
    have he:=congrArg norm h
    simpa only [angularRadialPoint_norm x d p b r hr,norm_zero] using he
  · rintro rfl
    exact angularRadialPoint_zero x d p b

theorem angularRadialPoint_equal (p q : CapSurface x) (b c r s : ℝ)
    (hb : ‖b‖≤curtainRibbonWidth x d) (hc : ‖c‖≤curtainRibbonWidth x d)
    (hr : 0<r) (hs : 0≤s)
    (he : angularRadialPoint x d p b r=angularRadialPoint x d q c s) :
    r=s ∧ p=q ∧ b=c := by
  have hrs : r=s := by
    simpa only [angularRadialPoint_norm x d p b r hr.le,
      angularRadialPoint_norm x d q c s hs] using congrArg norm he
  have ha : curtainRibbonAmbient x d (p,b)=curtainRibbonAmbient x d (q,c) := by
    have hh:=congrArg (fun y:E4=>r⁻¹•y) he
    simpa only [angularRadialPoint,←hrs,smul_smul,inv_mul_cancel₀ hr.ne',one_smul] using hh
  have hpair : (p,b)=(q,c) := curtainNormalRibbon_injOn_closed x d hb hc
    (Subtype.ext ha)
  exact ⟨hrs,congrArg Prod.fst hpair,congrArg Prod.snd hpair⟩

theorem angularRadialPoint_not_curtain (p : CapSurface x) (b r : ℝ)
    (hb : ‖b‖≤curtainRibbonWidth x d) (hb0 : b≠0) (hr : 0≤r) :
    angularRadialPoint x d p b r∉sourceRadialCurtain x d := by
  intro hm
  obtain ⟨q,s,hqs,hs1,he⟩ := (sourceRadialCurtain_mem_iff x d _).mp hm
  have hs : 0<s := (capRadialScale_pos x d q).trans_le hqs
  have he' : angularRadialPoint x d q 0 s=angularRadialPoint x d p b r := by
    simpa only [angularRadialPoint,curtainRibbonAmbient_zero,SeifertRadialPushIn.ambient] using he
  have hbzero : ‖(0:ℝ)‖≤curtainRibbonWidth x d := by
    simpa only [norm_zero] using (curtainRibbonWidth_pos x d).le
  have hh:=angularRadialPoint_equal x d q p 0 b s r hbzero hb hs hr he'
  exact hb0 hh.2.2.symm

theorem angularRadialPoint_mem_slit (p : CapSurface x) (b r : ℝ)
    (hb : ‖b‖≤curtainRibbonWidth x d) (hb0 : b≠0) (hr : 0≤r) (hr1 : r≤1) :
    angularRadialPoint x d p b r∈sourceCurtainComplementSet x d :=
  ⟨mem_closedBall_zero_iff.mpr (by rw [angularRadialPoint_norm x d p b r hr];exact hr1),
    angularRadialPoint_not_curtain x d p b r hb hb0 hr⟩

def angularRadialSlit (b : ℝ) (hb : ‖b‖≤curtainRibbonWidth x d) (hb0 : b≠0) :
    C(CapSurface x × I,SourceCapSlit x d) where
  toFun q:=⟨angularRadialPoint x d q.1 b q.2,
    angularRadialPoint_mem_slit x d q.1 b q.2 hb hb0 q.2.property.1 q.2.property.2⟩
  continuous_toFun:=by
    have h1 : Continuous (fun q:CapSurface x × I => curtainRibbonAmbient x d (q.1,b)) :=
      (curtainRibbonAmbient_smooth x d).continuous.comp (continuous_fst.prodMk continuous_const)
    exact ((continuous_subtype_val.comp continuous_snd).smul h1).subtype_mk _

theorem angularRadialSlit_actual (b : ℝ) (hb : ‖b‖≤curtainRibbonWidth x d) (hb0 : b≠0)
    (p : CapSurface x) (r : I) :
    (angularRadialSlit x d b hb hb0 (p,r)).val=
      (r:ℝ)•curtainRibbonAmbient x d (p,b) := rfl

theorem angularRadialSlit_origin (b : ℝ) (hb : ‖b‖≤curtainRibbonWidth x d) (hb0 : b≠0)
    (p : CapSurface x) :
    angularRadialSlit x d b hb hb0 (p,0)=sourceCapSlitOrigin x d := by
  apply Subtype.ext
  exact angularRadialPoint_zero x d p b

/-- Distinct angular offsets may meet only at the literal origin; the
claim covers both the body and all radial annuli. -/
theorem angularRadialPoint_distinct_offsets (p q : CapSurface x) (b c r s : ℝ)
    (hb : ‖b‖≤curtainRibbonWidth x d) (hc : ‖c‖≤curtainRibbonWidth x d)
    (hbc : b≠c) (hr : 0≤r) (hs : 0≤s)
    (he : angularRadialPoint x d p b r=angularRadialPoint x d q c s) :
    r=0 ∧ s=0 := by
  have hr0 : r=0 := by
    by_contra hn
    exact hbc (angularRadialPoint_equal x d p q b c r s hb hc
      (lt_of_le_of_ne hr (Ne.symm hn)) hs he).2.2
  refine ⟨hr0,?_⟩
  have hh:=congrArg norm he
  rw [angularRadialPoint_norm x d p b r hr,
    angularRadialPoint_norm x d q c s hs,hr0] at hh
  exact hh.symm

#print axioms angularRadialPoint_equal
#print axioms angularRadialPoint_not_curtain
#print axioms angularRadialPoint_distinct_offsets
end KnotHolonomy.ContractRevision20261109.SourceCapAngularCone
