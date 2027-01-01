import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingWholeLift
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (C : AdaptedNormalChart G)
open GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
variable (n : ℕ) (hn : 0<n)
theorem incomingNormal_bound (z : IncomingNativeFilledSeam x d n) : ‖z.val.2‖<‖unknotNormalReadout‖+1 := by
  let p := incomingAttachmentCapPoint x d z.val.1
  have hp : p.val ∈ Metric.ball 0 1 := p.property
  have hb : ‖p.val‖<1 := by simpa only [Metric.mem_ball,dist_zero_right] using hp
  rw [incomingNativeSeam_radius]
  have hh := unknotNormalReadout.le_opNorm p.val
  have hle := mul_le_mul_of_nonneg_left hb.le (norm_nonneg unknotNormalReadout)
  change ‖unknotNormalReadout p.val‖ < ‖unknotNormalReadout‖+1; linarith
include hn in
theorem incomingBox_seedDetermines (a : axisPlane) (R : ℝ)
    (L T : C(Metric.ball a R × fullDisk R,IncomingNativeFilledSeam x d n))
    (phys : ∀ q, originalCollarAmbient x d G false (L q).val.1=originalCollarAmbient x d G false (T q).val.1)
    (axis : ∀ q,(L q).val.2=0 ↔ q.2.val=0)
    (v : Metric.ball a R × puncturedNativeDisk R)
    (seed : L (v.1,capDiskIncl v.2)=T (v.1,capDiskIncl v.2)) : L=T := by
  let B := Metric.ball a R
  let M := ‖unknotNormalReadout‖+1
  let i (q : B × puncturedNativeDisk R) : B × fullDisk R := (q.1,capDiskIncl q.2)
  have ci : Continuous i := by dsimp [i,capDiskIncl]; fun_prop
  have par (q : B × fullDisk R) : (L q).val.1=(T q).val.1 := (originalCollar_embedding x d G false).injective (phys q)
  have cv (q) : coverMap n (L q).val.2=coverMap n (T q).val.2 := by
    rw [(L q).property,(T q).property,par q]
  have rad (q) : ‖(L q).val.2‖=‖(T q).val.2‖ := by simpa only [coverMap_norm] using congrArg norm (cv q)
  have ln (q : B × puncturedNativeDisk R) : (L (i q)).val.2≠0 := fun h=>q.2.property.1 ((axis _).mp h)
  have tn (q : B × puncturedNativeDisk R) : (T (i q)).val.2≠0 := by
    apply norm_pos_iff.mp; rw [←rad (i q)]; exact norm_pos_iff.mpr (ln q)
  let l (q : B × puncturedNativeDisk R) : puncturedNativeDisk M :=
    ⟨(L (i q)).val.2,ln q,incomingNormal_bound x d n _⟩
  let t (q : B × puncturedNativeDisk R) : puncturedNativeDisk M :=
    ⟨(T (i q)).val.2,tn q,incomingNormal_bound x d n _⟩
  have cc : Continuous (fun s : IncomingNativeFilledSeam x d n=>s.val.2) := continuous_snd.comp continuous_subtype_val
  have cl : Continuous l := (cc.comp (L.continuous.comp ci)).subtype_mk _
  have ct : Continuous t := (cc.comp (T.continuous.comp ci)).subtype_mk _
  letI : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp (convex_ball a R).isPreconnected
  letI := nativeDisk_pathConnected v.2
  have e : l=t := (nativeDiskCover_isCoveringMap n hn M).eq_of_comp_eq cl ct
    (funext (fun q=>Subtype.ext (cv (i q)))) v (Subtype.ext (congrArg (fun s : IncomingNativeFilledSeam x d n=>s.val.2) seed))
  apply ContinuousMap.ext
  intro q
  refine Subtype.ext (Prod.ext (par q) ?_)
  by_cases h : q.2.val=0
  · have hl := (axis q).mpr h
    have ht : (T q).val.2=0 := norm_eq_zero.mp (by rw [←rad q,hl,norm_zero])
    exact hl.trans ht.symm
  · exact congrArg Subtype.val (congrFun e (q.1,⟨q.2.val,h,q.2.property⟩))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingBox_seedDetermines
