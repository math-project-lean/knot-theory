import KnotHolonomy.ContractRevision20261109.SourceCapInteriorMembrane

/-! The ORIGINAL raw positive/negative normal offset, mapped by the SAME
SOURCE embedding, is read through the actual interior angular ribbon.
One radius is chosen from the compact core before any loops. Separation
from the WHOLE original surface is inherited from the proved raw geometry,
not assumed. The sign of the readout is a subsequent derivative argument. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapRawOffsetRibbon
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011 TargetSeifertPairing TargetPushOffSeparation
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCoorientation SourceActualCurtainNormalRibbon
open SourceActualCurtainRibbonInjectivity SourceCurtainInteriorRibbon
open SourceCurtainStarRibbonDomain SourceCurtainStarTube
open SourceActualCapUniformInjectivity SourceIntrinsicCollarClamp SourceCapInteriorMembrane

theorem capRawPositive (x : TargetSpectralPoint) : 0<x.m :=
  lt_of_lt_of_le (by decide : 0<(2:ℕ)) x.hm

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capRawOffsetSphere (q : CapSurface x × ℝ) : S3 :=
  capRawSphereEmbedding x d (capRawInclusion x q.1+q.2•capRawNormal x q.1)

theorem capRawOffsetSphere_smooth :
    ContMDiff CurtainRibbonModel (𝓡 3) ∞ (capRawOffsetSphere x d) :=
  (capRawSphereEmbedding x d).contMDiff.comp
    (((capRawInclusion_smooth x).comp contMDiff_fst).add
      (contMDiff_snd.smul ((capRawNormal_smooth x).comp contMDiff_fst)))

theorem capRawOffsetSphere_actual (p : CapSurface x) (b : ℝ) :
    capRawOffsetSphere x d (p,b)=
      capRawSphereEmbedding x d (rawNormalOffset x.m (capRawPositive x) b p) := rfl

theorem capRawOffsetSphere_zero (p : CapSurface x) :
    capRawOffsetSphere x d (p,0)=sourceCapSphereEmbedding x d p := by
  apply Subtype.ext
  change capRawAmbient x d (capRawInclusion x p+0•capRawNormal x p)=_
  rw [zero_smul,add_zero,capRawAmbient_surface_value]
  rfl

def capRawSeparationWidth : ℝ := separationWidth x.m (capRawPositive x)

theorem capRawSeparationWidth_pos : 0<capRawSeparationWidth x :=
  separationWidth_pos x.m (capRawPositive x)

theorem capRawOffsetSphere_not_surface (p : CapSurface x) (b : ℝ)
    (hb : ‖b‖<capRawSeparationWidth x) (hb0 : b≠0) :
    capRawOffsetSphere x d (p,b)∉range (sourceCapSphereEmbedding x d) := by
  rintro ⟨q,hq⟩
  have he : rawNormalOffset x.m (capRawPositive x) b p=capRawInclusion x q := by
    apply (capRawSphereEmbedding x d).isEmbedding.injective
    rw [←capRawOffsetSphere_actual,←hq,←capRawOffsetSphere_zero x d q]
    simp only [capRawOffsetSphere,zero_smul,add_zero]
  have hnot:=rawNormalOffset_small_not_mem x.m (capRawPositive x) b
    (by simpa only [Real.norm_eq_abs,capRawSeparationWidth] using hb) hb0 p
  rw [he] at hnot
  exact hnot q.property

def capRawRibbonDomain : Set (CapSurface x × ℝ) :=
  capRawOffsetSphere x d ⁻¹' (curtainStarTube x d).target

theorem capRawRibbonDomain_isOpen : IsOpen (capRawRibbonDomain x d) :=
  (curtainStarTube x d).open_target.preimage (capRawOffsetSphere_smooth x d).continuous

theorem capRawRibbonDomain_zero (p : CapSurface x)
    (hp : boundaryModel.IsInteriorPoint p) : (p,0)∈capRawRibbonDomain x d := by
  change capRawOffsetSphere x d (p,0)∈(curtainStarTube x d).target
  rw [capRawOffsetSphere_zero]
  exact curtainStarTube_interior_surface_target x d p hp

theorem exists_capRawRibbonRadius :
    ∃ r : ℝ,0<r ∧ ∀ p∈capClampCore x d,∀ b : ℝ,‖b‖≤r→(p,b)∈capRawRibbonDomain x d := by
  let A:=capClampCore x d
  letI : CompactSpace A := isCompact_iff_compactSpace.mp (capClampCore_isClosed x d).isCompact
  let H : A × ℝ→CapSurface x × ℝ:=fun q=>(q.1.val,q.2)
  have hH : Continuous H:=by fun_prop
  obtain ⟨r,hr,hgood⟩:=compact_base_uniform_closed_radius
    (H ⁻¹' capRawRibbonDomain x d)
    ((capRawRibbonDomain_isOpen x d).preimage hH)
    (fun p=>capRawRibbonDomain_zero x d p.val (capClampCore_interior x d p.val p.property))
  exact ⟨r,hr,fun p hp b hb=>hgood ⟨p,hp⟩ b hb⟩

def capRawRibbonRadius : ℝ := (exists_capRawRibbonRadius x d).choose

theorem capRawRibbonRadius_pos : 0<capRawRibbonRadius x d :=
  (exists_capRawRibbonRadius x d).choose_spec.1

def capRawComparisonRadius : ℝ := min (capRawRibbonRadius x d) (capRawSeparationWidth x/2)

theorem capRawComparisonRadius_pos : 0<capRawComparisonRadius x d :=
  lt_min (capRawRibbonRadius_pos x d) (div_pos (capRawSeparationWidth_pos x) (by norm_num))

theorem capRawComparisonRadius_lt_separation : capRawComparisonRadius x d<capRawSeparationWidth x := by
  have h:=min_le_right (capRawRibbonRadius x d) (capRawSeparationWidth x/2)
  change capRawComparisonRadius x d≤capRawSeparationWidth x/2 at h
  linarith [capRawSeparationWidth_pos x]

theorem capRawComparisonRadius_domain (p : CapSurface x) (hp : p∈capClampCore x d)
    (b : ℝ) (hb : ‖b‖≤capRawComparisonRadius x d) : (p,b)∈capRawRibbonDomain x d :=
  (exists_capRawRibbonRadius x d).choose_spec.2 p hp b
    (hb.trans (min_le_left _ _))

def capRawRibbonParameters (q : CapSurface x × ℝ) : CapSurface x × ℝ :=
  (curtainStarTube x d).symm (capRawOffsetSphere x d q)

theorem capRawRibbonParameters_smooth :
    ContMDiffOn CurtainRibbonModel CurtainRibbonModel ∞ (capRawRibbonParameters x d)
      (capRawRibbonDomain x d) :=
  (curtainStarTube x d).contMDiffOn_invFun.comp
    (capRawOffsetSphere_smooth x d).contMDiffOn (fun _ h=>h)

theorem capRawRibbonParameters_zero (p : CapSurface x)
    (hp : boundaryModel.IsInteriorPoint p) : capRawRibbonParameters x d (p,0)=(p,0) := by
  rw [capRawRibbonParameters,capRawOffsetSphere_zero,curtainStarTube_inverse_zero x d p hp]

theorem capRawRibbonParameters_source (q : CapSurface x × ℝ) (hq : q∈capRawRibbonDomain x d) :
    capRawRibbonParameters x d q∈curtainRibbonStarDomain x d :=
  (curtainStarTube x d).map_target hq

theorem capRawRibbonParameters_readback (q : CapSurface x × ℝ) (hq : q∈capRawRibbonDomain x d) :
    curtainNormalRibbon x d (capRawRibbonParameters x d q)=capRawOffsetSphere x d q :=
  (curtainStarTube x d).right_inv hq

theorem capRawRibbonParameters_normal_bound (q : CapSurface x × ℝ)
    (hq : q∈capRawRibbonDomain x d) :
    ‖(capRawRibbonParameters x d q).2‖<curtainRibbonWidth x d :=
  (curtainRibbonStarDomain_subset x d (capRawRibbonParameters_source x d q hq)).2.2

theorem capRawRibbonParameters_normal_ne_zero (p : CapSurface x) (hp : p∈capClampCore x d)
    (b : ℝ) (hb : ‖b‖≤capRawComparisonRadius x d) (hb0 : b≠0) :
    (capRawRibbonParameters x d (p,b)).2≠0 := by
  intro he
  have hd:=capRawComparisonRadius_domain x d p hp b hb
  have hrec:=capRawRibbonParameters_readback x d (p,b) hd
  have hpq : capRawRibbonParameters x d (p,b)=((capRawRibbonParameters x d (p,b)).1,0):=
    Prod.ext rfl he
  rw [hpq,curtainNormalRibbon_zero] at hrec
  exact capRawOffsetSphere_not_surface x d p b
    (hb.trans_lt (capRawComparisonRadius_lt_separation x d)) hb0 ⟨_,hrec⟩

#print axioms capRawOffsetSphere_not_surface
#print axioms exists_capRawRibbonRadius
#print axioms capRawRibbonParameters_normal_ne_zero
end KnotHolonomy.ContractRevision20261109.SourceCapRawOffsetRibbon
