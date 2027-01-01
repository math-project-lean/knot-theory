import KnotHolonomy.ContractRevision20261109.SourceCapCircularStripLift

/-! Joint continuity in the actual positive angular amplitude, cap point,
and outward time. One original covering homotopy lift supplies the family;
uniqueness identifies it with the already checked fixed-amplitude lift. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapCircularJointLift
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceCapAngularNormalBox
open SourceCapNormalClockHomotopy SourceCapCircularParameters SourceCapInwardAngularSlit
open SourceCapCircularStripLift SourceActualCapSlitContraction SourceActualCapSlitSheets
open SourceActualCapCyclicCover

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev CapPositiveAngularAmplitude := {a:ℝ // 0<a ∧ a≤capAngularBoxWidth x d}

def capCircularJointBase :
    C(I×(CapPositiveAngularAmplitude x d×CapInteriorCore x d),SourceCapComplement x d) where
  toFun q:=capCircularOutwardStrip x d q.2.1.val q.2.1.property.1 q.2.1.property.2 (q.1,q.2.2)
  continuous_toFun:=by
    have ha:Continuous (fun q:I×(CapPositiveAngularAmplitude x d×CapInteriorCore x d)=>q.2.1.val):=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    have hc:Continuous (fun q:I×(CapPositiveAngularAmplitude x d×CapInteriorCore x d)=>
        normalCirclePair (clockwiseParameter (outerHalfTime q.1))):=
      normalCirclePair_continuous.comp (clockwiseParameter.continuous.comp
        (outerHalfTime.continuous.comp continuous_fst))
    exact (capAngularNormalBoxMap x d).continuous.comp
      ((continuous_snd.comp continuous_snd).prodMk ((ha.smul hc).subtype_mk _))

def capCircularJointStartSlit :
    C(CapPositiveAngularAmplitude x d×CapInteriorCore x d,SourceCapSlit x d) where
  toFun q:=capCircularStartSlit x d q.1.val q.1.property.1 q.1.property.2 q.2
  continuous_toFun:=by
    apply continuous_induced_rng.mpr
    change Continuous (fun q:CapPositiveAngularAmplitude x d×CapInteriorCore x d=>
      capAngularNormalPoint x d q.2.val (q.1.val•normalCirclePair (clockwiseParameter (innerHalfTime 1))))
    exact (capAngularNormalPoint_continuous x d).comp
      ((continuous_subtype_val.comp continuous_snd).prodMk
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const))

variable (n : ℕ) (e : CapSlitCoverFiber x d n)

def capCircularJointInitial :
    C(CapPositiveAngularAmplitude x d×CapInteriorCore x d,CapCyclicComplementCover x d n) :=
  (capSlitSheet x d n e).comp (capCircularJointStartSlit x d)

theorem capCircularJointInitial_projection (q : CapPositiveAngularAmplitude x d×CapInteriorCore x d) :
    capCircularJointBase x d (0,q)=
      capCyclicCoverProjection x d n (capCircularJointInitial x d n e q) :=
  capCircularStripInitial_projection x d q.1.val q.1.property.1 q.1.property.2 n e q.2

def capCircularJointLift :
    C(I×(CapPositiveAngularAmplitude x d×CapInteriorCore x d),CapCyclicComplementCover x d n) :=
  (capCyclicCoverProjection_isCovering x d n).liftHomotopy
    (capCircularJointBase x d) (capCircularJointInitial x d n e)
    (capCircularJointInitial_projection x d n e)

theorem capCircularJointLift_projection (q : I×(CapPositiveAngularAmplitude x d×CapInteriorCore x d)) :
    capCyclicCoverProjection x d n (capCircularJointLift x d n e q)=capCircularJointBase x d q :=
  congr_fun ((capCyclicCoverProjection_isCovering x d n).liftHomotopy_lifts
    (capCircularJointBase x d) (capCircularJointInitial x d n e)
    (capCircularJointInitial_projection x d n e)) q

theorem capCircularJointLift_zero (q : CapPositiveAngularAmplitude x d×CapInteriorCore x d) :
    capCircularJointLift x d n e (0,q)=capCircularJointInitial x d n e q :=
  (capCyclicCoverProjection_isCovering x d n).liftHomotopy_zero
    (capCircularJointBase x d) (capCircularJointInitial x d n e)
    (capCircularJointInitial_projection x d n e) q

theorem capCircularJointLift_fixed (a : CapPositiveAngularAmplitude x d) (s : I)
    (p : CapInteriorCore x d) :
    capCircularJointLift x d n e (s,(a,p))=
      capCircularStripLift x d a.val a.property.1 a.property.2 n e (s,p) := by
  let F : C(I×CapInteriorCore x d,CapCyclicComplementCover x d n) :=
    (capCircularJointLift x d n e).comp
      ⟨fun q=>(q.1,(a,q.2)),continuous_fst.prodMk (continuous_const.prodMk continuous_snd)⟩
  have he:F=capCircularStripLift x d a.val a.property.1 a.property.2 n e:=by
    apply ((capCyclicCoverProjection_isCovering x d n).eq_liftHomotopy_iff'
      (capCircularStripInitial_projection x d a.val a.property.1 a.property.2 n e) F).mpr
    constructor
    · funext q
      exact capCircularJointLift_projection x d n e (q.1,(a,q.2))
    · intro q
      exact capCircularJointLift_zero x d n e (a,q)
  exact congrArg (fun G:C(I×CapInteriorCore x d,CapCyclicComplementCover x d n)=>G (s,p)) he

#print axioms capCircularJointLift
#print axioms capCircularJointLift_fixed
end KnotHolonomy.ContractRevision20261109.SourceCapCircularJointLift
