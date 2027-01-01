import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualReciprocalGerms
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
open SourceActualSeifertCap SourceActualCapCyclicCover
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceCapBranchedTopology
include hn in
theorem originalBoxReturn (a : axisPlane) (R : ℝ)
    (K : C(Metric.ball a R × fullDisk R,Model 4))
    (src : ∀ q : Metric.ball a R × fullDisk R,originalBoxPos q∈uniformizingSource G n C)
    (tgt : ∀ q,K q∈uniformizingSource G n C)
    (phys : ∀ q,uniformizingMap G n C (K q)=uniformizingMap G n C (originalBoxPos q))
    (v : Metric.ball a R × puncturedNativeDisk R)
    (seed : K (v.1,capDiskIncl v.2)=originalBoxPos (v.1,capDiskIncl v.2)) :
    ∀ q,K q=originalBoxPos q := by
  let B := Metric.ball a R
  let J (q : B × fullDisk R) := axisBoxJoin (q.1.val,q.2.val)
  have proj (q) : normalUniformizingCoordinates n (K q)=normalUniformizingCoordinates n (J q) :=
    C.chart.injOn (tgt q) (src q) (phys q)
  have nor (q) : coverMap n (normalProjection (K q))=coverMap n q.2.val := by
    have hh := congrArg normalProjection (proj q)
    simpa only [normalProjection_normalUniformizingCoordinates,J,join_normproj] using hh
  have rad (q) : ‖normalProjection (K q)‖=‖q.2.val‖ := by
    simpa only [coverMap_norm] using congrArg norm (nor q)
  let i (q : B × puncturedNativeDisk R) : B × fullDisk R := (q.1,capDiskIncl q.2)
  have ci : Continuous i := by dsimp [i,capDiskIncl]; fun_prop
  let L (q : B × puncturedNativeDisk R) : puncturedNativeDisk R := ⟨normalProjection (K (i q)),by
    constructor
    · apply norm_pos_iff.mp
      rw [rad]; exact norm_pos_iff.mpr q.2.property.1
    · rw [rad]; exact q.2.property.2⟩
  have cl : Continuous L := (normalProjection.continuous.comp (K.continuous.comp ci)).subtype_mk _
  letI : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp (convex_ball a R).isPreconnected
  letI := nativeDisk_pathConnected v.2
  have L_eq : L = (Prod.snd : B × puncturedNativeDisk R → puncturedNativeDisk R) :=
    (nativeDiskCover_isCoveringMap n hn R).eq_of_comp_eq cl continuous_snd
      (funext (fun q => Subtype.ext (nor (i q)))) v (Subtype.ext (by
        change normalProjection (K (v.1,capDiskIncl v.2))=_
        rw [seed]; exact join_normproj (v.1.val,v.2.val)))
  intro q
  have normeq : normalProjection (K q)=q.2.val := by
    by_cases hz : q.2.val=0
    · rw [hz]; apply norm_eq_zero.mp; rw [rad,hz,norm_zero]
    · exact congrArg Subtype.val (congrFun L_eq (q.1,⟨q.2.val,hz,q.2.property⟩))
  have he := proj q
  rw [join_cov (n:=n) (q.1.val,q.2.val)] at he
  change tangentialProjection (K q)+normalInclusion (coverMap n (normalProjection (K q))) =
    q.1.val + normalInclusion (coverMap n q.2.val) at he
  rw [normeq] at he
  have et := add_right_cancel he
  rw [←original_native_decomposition (K q),et,normeq]; rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.originalBoxReturn
