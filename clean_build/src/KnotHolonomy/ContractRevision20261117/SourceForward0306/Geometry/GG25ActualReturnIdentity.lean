import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualFilledTailLift
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261109.SourceNativeDiskRadial KnotHolonomy.ContractRevision20261109.SourceCapLocalNativeLift
theorem actualReturn_identity (hn : 0<n) (a : axisPlane) (R : ℝ)
    (G : C(Metric.ball a R × fullDisk R, Model 4))
    (src : ∀ q : Metric.ball a R × fullDisk R, axisBoxJoin (q.1.val,q.2.val) ∈ actualStrictTail S p₁)
    (tgt : ∀ q, G q ∈ actualStrictTail S p₁)
    (phys : ∀ q, F₁ (G q)=F₁ (axisBoxJoin (q.1.val,q.2.val)))
    (v : Metric.ball a R × puncturedNativeDisk R)
    (seed : G (v.1,capDiskIncl v.2)=axisBoxJoin (v.1.val,v.2.val)) :
    ∀ q, G q=axisBoxJoin (q.1.val,q.2.val) := by
  let B := Metric.ball a R
  let J (q : B × fullDisk R) := axisBoxJoin (q.1.val,q.2.val)
  have proj (q) : N (G q)=N (J q) :=
    (C₁).chart.injOn (tgt q).1 (src q).1 (phys q)
  have nor (q) : coverMap n (normalProjection (G q))=coverMap n q.2.val := by
    have hh := congrArg normalProjection (proj q)
    simpa only [normalProjection_normalUniformizingCoordinates,J,join_normproj] using hh
  have rad (q) : ‖normalProjection (G q)‖=‖q.2.val‖ := by
    simpa only [coverMap_norm] using congrArg norm (nor q)
  let i (q : B × puncturedNativeDisk R) : B × fullDisk R := (q.1,capDiskIncl q.2)
  have ci : Continuous i := by dsimp [i,capDiskIncl]; fun_prop
  let L (q : B × puncturedNativeDisk R) : puncturedNativeDisk R := ⟨normalProjection (G (i q)),by
    constructor
    · apply norm_pos_iff.mp
      rw [rad]; exact norm_pos_iff.mpr q.2.property.1
    · rw [rad]; exact q.2.property.2⟩
  have cl : Continuous L := (normalProjection.continuous.comp (G.continuous.comp ci)).subtype_mk _
  letI : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp (convex_ball a R).isPreconnected
  letI := nativeDisk_pathConnected v.2
  have L_eq : L = (Prod.snd : B × puncturedNativeDisk R → puncturedNativeDisk R) :=
    (nativeDiskCover_isCoveringMap n hn R).eq_of_comp_eq cl continuous_snd
      (funext (fun q => Subtype.ext (nor (i q)))) v (Subtype.ext (by
        change normalProjection (G (v.1,capDiskIncl v.2))=_
        rw [seed,join_normproj]))
  intro q
  have normeq : normalProjection (G q)=q.2.val := by
    by_cases hz : q.2.val=0
    · rw [hz]; apply norm_eq_zero.mp; rw [rad,hz,norm_zero]
    · exact congrArg Subtype.val (congrFun L_eq (q.1,⟨q.2.val,hz,q.2.property⟩))
  have he := proj q
  rw [join_cov (n:=n) (q.1.val,q.2.val)] at he
  change tangentialProjection (G q)+normalInclusion (coverMap n (normalProjection (G q))) =
    q.1.val + normalInclusion (coverMap n q.2.val) at he
  rw [normeq] at he
  have et := add_right_cancel he
  rw [←original_native_decomposition (G q),et,normeq]; rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualReturn_identity
