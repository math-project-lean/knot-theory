import KnotHolonomy.ContractRevision20261109.SourceCapRawComparisonParameters

/-! An actual homotopy in S3 minus the WHOLE unchanged SOURCE surface.
The internally selected original raw normal offset first changes only its
inverse angular level, then returns its inverse base coordinate to the same
original point. Both signs are retained. No linking value is assigned. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapRawAngularHomotopy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Unknotting.KnotType
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCoorientation SourceActualCurtainNormalRibbon SourceActualCurtainRibbonInjectivity
open SourceCapAngularNormalBox SourceCapFiniteRepresentativeLocation SourceCapFiniteLocalSlide
open SourceCapOneSidedLevelHomotopy SourceCapRawOffsetRibbon SourceCapRawComparisonParameters

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev CapSphereSurfaceComplement := {y : S3 | y∉range (sourceCapSphereEmbedding x d)}

theorem capAngularSpherePoint_not_surface (p : CapSurface x) (b : ℝ)
    (hb : ‖b‖≤curtainRibbonWidth x d) (hb0 : b≠0) :
    curtainNormalRibbon x d (p,b)∉range (sourceCapSphereEmbedding x d) := by
  rintro ⟨q,hq⟩
  have hz:‖(0:ℝ)‖≤curtainRibbonWidth x d:=by
    simpa only [norm_zero] using (curtainRibbonWidth_pos x d).le
  have he : (p,b)=(q,0):=curtainNormalRibbon_injOn_closed x d hb hz
    (hq.symm.trans (curtainNormalRibbon_zero x d q).symm)
  exact hb0 (congrArg Prod.snd he)

theorem capFiniteBodyOffset_nonzero (a : ℝ) (ha : 0<a) (positive : Bool) :
    capFiniteBodyOffset a positive≠0 := by
  cases positive <;> simp [capFiniteBodyOffset,ha.ne']

def capRawCoreOffset (positive : Bool) : C(CapInteriorCore x d,CapSphereSurfaceComplement x d) where
  toFun p:=⟨capRawOffsetSphere x d (p.val,capRawSignedStep x d positive),
    capRawOffsetSphere_not_surface x d p.val _
      ((capRawSignedStep_bound x d positive).trans_lt (capRawComparisonRadius_lt_separation x d))
      (capRawSignedStep_ne_zero x d positive)⟩
  continuous_toFun:=((capRawOffsetSphere_smooth x d).continuous.comp
    (continuous_subtype_val.prodMk continuous_const)).subtype_mk _

def capAngularCoreOffset (a : ℝ) (ha : 0<a) (haw : a≤curtainRibbonWidth x d)
    (positive : Bool) : C(CapInteriorCore x d,CapSphereSurfaceComplement x d) where
  toFun p:=⟨curtainNormalRibbon x d (p.val,capFiniteBodyOffset a positive),
    capAngularSpherePoint_not_surface x d p.val _
      (by rw [finiteBodyOffset_norm a ha.le];exact haw) (capFiniteBodyOffset_nonzero a ha positive)⟩
  continuous_toFun:=((curtainNormalRibbon_smooth x d).continuous.comp
    (continuous_subtype_val.prodMk continuous_const)).subtype_mk _

def capRawAlignedOffset (a : ℝ) (ha : 0<a) (haw : a≤curtainRibbonWidth x d)
    (positive : Bool) : C(CapInteriorCore x d,CapSphereSurfaceComplement x d) where
  toFun p:=⟨curtainNormalRibbon x d ((capRawEndpointParameters x d positive p).1,
    capFiniteBodyOffset a positive),capAngularSpherePoint_not_surface x d _ _
      (by rw [finiteBodyOffset_norm a ha.le];exact haw) (capFiniteBodyOffset_nonzero a ha positive)⟩
  continuous_toFun:=((curtainNormalRibbon_smooth x d).continuous.comp
    ((capRawEndpointParameters x d positive).continuous.fst.prodMk continuous_const)).subtype_mk _

def capRawVerticalHomotopy (a : ℝ) (ha : 0<a) (haw : a≤curtainRibbonWidth x d)
    (positive : Bool) :
    (capRawCoreOffset x d positive).Homotopy (capRawAlignedOffset x d a ha haw positive) where
  toFun q:=⟨curtainNormalRibbon x d ((capRawEndpointParameters x d positive q.2).1,
      angularLevelBlend (capRawEndpointParameters x d positive q.2).2
        (capFiniteBodyOffset a positive) q.1),capAngularSpherePoint_not_surface x d _ _
      (angularLevelBlend_bound _ _ _ (capRawEndpointParameters_normal_bound x d positive q.2)
        (by rw [finiteBodyOffset_norm a ha.le];exact haw) q.1)
      (angularLevelBlend_ne_zero _ _ (capRawEndpointParameters_same_side x d a ha positive q.2) q.1)⟩
  continuous_toFun:=by
    have hP:Continuous (fun q:I×CapInteriorCore x d=>capRawEndpointParameters x d positive q.2):=
      (capRawEndpointParameters x d positive).continuous.comp continuous_snd
    have hB:Continuous (fun q:I×CapInteriorCore x d=>
        angularLevelBlend (capRawEndpointParameters x d positive q.2).2
          (capFiniteBodyOffset a positive) q.1):=by
      dsimp [angularLevelBlend]
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul hP.snd).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    exact ((curtainNormalRibbon_smooth x d).continuous.comp (hP.fst.prodMk hB)).subtype_mk _
  map_zero_left:=by
    intro p
    apply Subtype.ext
    have h0:angularLevelBlend (capRawEndpointParameters x d positive p).2
        (capFiniteBodyOffset a positive) (0:I)=(capRawEndpointParameters x d positive p).2:=by
      simp [angularLevelBlend]
    change curtainNormalRibbon x d ((capRawEndpointParameters x d positive p).1,
      angularLevelBlend (capRawEndpointParameters x d positive p).2
        (capFiniteBodyOffset a positive) (0:I))=_
    rw [h0]
    exact capRawEndpointParameters_readback x d positive p
  map_one_left:=by
    intro p
    apply Subtype.ext
    have h1:angularLevelBlend (capRawEndpointParameters x d positive p).2
        (capFiniteBodyOffset a positive) (1:I)=capFiniteBodyOffset a positive:=by
      simp [angularLevelBlend]
    change curtainNormalRibbon x d ((capRawEndpointParameters x d positive p).1,
      angularLevelBlend (capRawEndpointParameters x d positive p).2
        (capFiniteBodyOffset a positive) (1:I))=_
    rw [h1]
    rfl

def capRawBaseReturnHomotopy (a : ℝ) (ha : 0<a) (haw : a≤curtainRibbonWidth x d)
    (positive : Bool) :
    (capRawAlignedOffset x d a ha haw positive).Homotopy (capAngularCoreOffset x d a ha haw positive) where
  toFun q:=⟨curtainNormalRibbon x d ((capRawReturnParameters x d positive q).1,
    capFiniteBodyOffset a positive),capAngularSpherePoint_not_surface x d _ _
      (by rw [finiteBodyOffset_norm a ha.le];exact haw) (capFiniteBodyOffset_nonzero a ha positive)⟩
  continuous_toFun:=((curtainNormalRibbon_smooth x d).continuous.comp
    ((capRawReturnParameters x d positive).continuous.fst.prodMk continuous_const)).subtype_mk _
  map_zero_left:=by
    intro p
    apply Subtype.ext
    change curtainNormalRibbon x d ((capRawReturnParameters x d positive (0,p)).1,
      capFiniteBodyOffset a positive)=_
    rw [capRawReturnParameters_zero]
    rfl
  map_one_left:=by
    intro p
    apply Subtype.ext
    change curtainNormalRibbon x d ((capRawReturnParameters x d positive (1,p)).1,
      capFiniteBodyOffset a positive)=_
    rw [capRawReturnParameters_one]
    rfl

def capRawAngularHomotopy (a : ℝ) (ha : 0<a) (haw : a≤curtainRibbonWidth x d)
    (positive : Bool) :
    (capRawCoreOffset x d positive).Homotopy (capAngularCoreOffset x d a ha haw positive) :=
  (capRawVerticalHomotopy x d a ha haw positive).trans
    (capRawBaseReturnHomotopy x d a ha haw positive)

theorem capRawCoreOffset_original (positive : Bool) (p : CapInteriorCore x d) :
    (capRawCoreOffset x d positive p).val=capRawSphereEmbedding x d
      (KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset x.m
        (capRawPositive x) (capRawSignedStep x d positive) p.val) := rfl

theorem capAngularCoreOffset_actual (a : ℝ) (ha : 0<a) (haw : a≤curtainRibbonWidth x d)
    (positive : Bool) (p : CapInteriorCore x d) :
    (capAngularCoreOffset x d a ha haw positive p).val=
      curtainNormalRibbon x d (p.val,capFiniteBodyOffset a positive) := rfl

#print axioms capRawAngularHomotopy
#print axioms capRawCoreOffset_original
end KnotHolonomy.ContractRevision20261109.SourceCapRawAngularHomotopy
