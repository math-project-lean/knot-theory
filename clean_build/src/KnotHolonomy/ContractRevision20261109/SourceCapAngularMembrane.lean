import KnotHolonomy.ContractRevision20261109.SourceCapAngularCone
import KnotHolonomy.ContractRevision20261109.SourceCapBranchedTopology

/-! The same angular radial cone is split at the ORIGINAL variable cap
radius. The body and annulus are literal continuous maps into the original
slit and therefore into any of its actual sheets. In particular the annulus
is not assigned a homology class or intersection contribution by definition. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Metric ContinuousMap
open scoped unitInterval

namespace KnotHolonomy.ContractRevision20261109.SourceCapAngularMembrane
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapNormalCharts SourceActualCapRadialCurtain SourceActualCapSlitContraction
open SourceActualCapSlitSheets SourceActualCapSlitDeck SourceActualCapCyclicCover
open SourceActualCapPositiveDeck SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceActualCurtainNormalRibbon SourceActualCurtainRibbonInjectivity SourceCapAngularCone

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem angularBodyRadius_mem (p : CapSurface x) (t : I) :
    capRadialScale x d p*(t:ℝ) ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact mul_nonneg (capRadialScale_pos x d p).le t.property.1
  · have h:=mul_le_mul_of_nonneg_left t.property.2 (capRadialScale_pos x d p).le
    simpa only [mul_one] using h.trans (by simpa only [mul_one] using (capRadialScale_bounds x d p).2)

def angularBodyRadius : C(CapSurface x × I,I) where
  toFun q:=⟨capRadialScale x d q.1*(q.2:ℝ),angularBodyRadius_mem x d q.1 q.2⟩
  continuous_toFun:=by
    have hr : Continuous (fun q:CapSurface x × I=>capRadialScale x d q.1):=
      (capRadialScale_continuous x d).comp continuous_fst
    exact (hr.mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

def angularAnnulusRadius : C(CapSurface x × I,I) where
  toFun q:=⟨capRadialScale x d q.1+(1-capRadialScale x d q.1)*(q.2:ℝ),by
    have hb:=capRadialScale_bounds x d q.1
    have ht:=q.2.property
    constructor
    · have hn:=mul_nonneg (sub_nonneg.mpr hb.2) ht.1
      linarith
    · have hn:=mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hb.2)
      nlinarith⟩
  continuous_toFun:=by
    have hr:Continuous (fun q:CapSurface x × I=>capRadialScale x d q.1):=
      (capRadialScale_continuous x d).comp continuous_fst
    exact (hr.add ((continuous_const.sub hr).mul (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem angularBodyRadius_zero (p : CapSurface x) : angularBodyRadius x d (p,0)=0 := by
  apply Subtype.ext
  exact mul_zero _

theorem angularAnnulusRadius_one (p : CapSurface x) : angularAnnulusRadius x d (p,1)=1 := by
  apply Subtype.ext
  change capRadialScale x d p+(1-capRadialScale x d p)*1=1
  ring

theorem angularBodyAnnulus_radius_join (p : CapSurface x) :
    angularBodyRadius x d (p,1)=angularAnnulusRadius x d (p,0) := by
  apply Subtype.ext
  change capRadialScale x d p*1=capRadialScale x d p+(1-capRadialScale x d p)*0
  ring

theorem angularAnnulusRadius_ge (p : CapSurface x) (t : I) :
    capRadialScale x d p≤(angularAnnulusRadius x d (p,t):ℝ) := by
  change capRadialScale x d p≤capRadialScale x d p+(1-capRadialScale x d p)*(t:ℝ)
  exact le_add_of_nonneg_right (mul_nonneg
    (sub_nonneg.mpr (capRadialScale_bounds x d p).2) t.property.1)

theorem angularAnnulusRadius_pos (p : CapSurface x) (t : I) :
    0<(angularAnnulusRadius x d (p,t):ℝ) :=
  (capRadialScale_pos x d p).trans_le (angularAnnulusRadius_ge x d p t)

variable (b : ℝ) (hb : ‖b‖≤curtainRibbonWidth x d) (hb0 : b≠0)

def angularBody : C(CapSurface x × I,SourceCapSlit x d) :=
  (angularRadialSlit x d b hb hb0).comp
    (ContinuousMap.fst.prodMk (angularBodyRadius x d))

def angularAnnulus : C(CapSurface x × I,SourceCapSlit x d) :=
  (angularRadialSlit x d b hb hb0).comp
    (ContinuousMap.fst.prodMk (angularAnnulusRadius x d))

theorem angularBody_actual (p : CapSurface x) (t : I) :
    (angularBody x d b hb hb0 (p,t)).val=
      (capRadialScale x d p*(t:ℝ))•curtainRibbonAmbient x d (p,b) := rfl

theorem angularAnnulus_actual (p : CapSurface x) (t : I) :
    (angularAnnulus x d b hb hb0 (p,t)).val=
      (capRadialScale x d p+(1-capRadialScale x d p)*(t:ℝ))•
        curtainRibbonAmbient x d (p,b) := rfl

theorem angularBody_origin (p : CapSurface x) :
    angularBody x d b hb hb0 (p,0)=sourceCapSlitOrigin x d := by
  change angularRadialSlit x d b hb hb0 (p,angularBodyRadius x d (p,0))=_
  rw [angularBodyRadius_zero,angularRadialSlit_origin]

theorem angularBodyAnnulus_join (p : CapSurface x) :
    angularBody x d b hb hb0 (p,1)=angularAnnulus x d b hb hb0 (p,0) := by
  change angularRadialSlit x d b hb hb0 (p,angularBodyRadius x d (p,1))=
    angularRadialSlit x d b hb hb0 (p,angularAnnulusRadius x d (p,0))
  rw [angularBodyAnnulus_radius_join]

theorem angularAnnulus_boundary (p : CapSurface x) :
    (angularAnnulus x d b hb hb0 (p,1)).val=curtainRibbonAmbient x d (p,b) := by
  change (angularRadialSlit x d b hb hb0 (p,angularAnnulusRadius x d (p,1))).val=_
  rw [angularAnnulusRadius_one,angularRadialSlit_actual]
  exact one_smul _ _

variable (n : ℕ) (e : CapSlitCoverFiber x d n)

def angularSheet : C(CapSurface x × I,CapFilledCarrier x d n) :=
  (⟨capCoverInclusion x d n,capCoverInclusion_continuous x d n⟩ :
    C(CapCyclicComplementCover x d n,CapFilledCarrier x d n)).comp
      ((capSlitSheet x d n e).comp (angularRadialSlit x d b hb hb0))

theorem angularSheet_projection (p : CapSurface x) (r : I) :
    (capBranchedProjection x d n (angularSheet x d b hb hb0 n e (p,r))).val=
      (r:ℝ)•curtainRibbonAmbient x d (p,b) := by
  change ((capCyclicCoverProjection x d n (capSlitSheet x d n e
    (angularRadialSlit x d b hb hb0 (p,r)))).val:E4)=_
  have h:=congrFun (capSlitSheet_projection x d n e)
    (angularRadialSlit x d b hb hb0 (p,r))
  exact congrArg (fun y:SourceCapComplement x d=>(y.val:E4)) h

theorem angularSheet_origin (p : CapSurface x) :
    angularSheet x d b hb hb0 n e (p,0)=capCoverInclusion x d n e.val := by
  change capCoverInclusion x d n (capSlitSheet x d n e
    (angularRadialSlit x d b hb hb0 (p,0)))=_
  rw [angularRadialSlit_origin,capSlitSheet_base]

/-- Only the genuine origin fibre can contain intersections between cones
of distinct offsets. All points in their added annuli have positive radius. -/
theorem angularSheet_distinct_offsets (c : ℝ) (hc : ‖c‖≤curtainRibbonWidth x d)
    (hc0 : c≠0) (hbc : b≠c) (f : CapSlitCoverFiber x d n)
    (p q : CapSurface x) (r s : I)
    (he : angularSheet x d b hb hb0 n e (p,r)=angularSheet x d c hc hc0 n f (q,s)) :
    (r:ℝ)=0 ∧ (s:ℝ)=0 := by
  have h:=congrArg (fun y:CapFilledCarrier x d n=>(capBranchedProjection x d n y).val) he
  rw [angularSheet_projection,angularSheet_projection] at h
  exact angularRadialPoint_distinct_offsets x d p q b c r s hb hc hbc r.property.1 s.property.1 h

/-- The added annulus contributes no intersections with any cone at a
distinct offset, in any genuine sheet of the same cap. -/
theorem angularAnnulusSheet_ne_other_cone (c : ℝ) (hc : ‖c‖≤curtainRibbonWidth x d)
    (hc0 : c≠0) (hbc : b≠c) (f : CapSlitCoverFiber x d n)
    (p q : CapSurface x) (t s : I) :
    angularSheet x d b hb hb0 n e (p,angularAnnulusRadius x d (p,t))≠
      angularSheet x d c hc hc0 n f (q,s) := by
  intro he
  have hz:=(angularSheet_distinct_offsets x d b hb hb0 n e c hc hc0 hbc f
    p q (angularAnnulusRadius x d (p,t)) s he).1
  exact (angularAnnulusRadius_pos x d p t).ne' hz

#print axioms angularBodyAnnulus_join
#print axioms angularAnnulus_boundary
#print axioms angularSheet_projection
#print axioms angularSheet_distinct_offsets
#print axioms angularAnnulusSheet_ne_other_cone
end KnotHolonomy.ContractRevision20261109.SourceCapAngularMembrane
