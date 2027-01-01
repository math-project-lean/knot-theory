import KnotHolonomy.ContractRevision20261109.SourceCurtainPolarNeighborhood

/-!
The exact SAME divisor and entire curtain in the generated global polar
neighborhood. The normal coordinate is r-alpha(p)+i b. The whole curtain,
including its boundary-degenerate intervals, is the nonnegative real cut.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceCurtainGlobalWedge
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapRadialCurtain SourceActualSphereBoundaryExtension SourceSphereBoundaryShift
open SourceCurtainTrimmedBase SourceCurtainShiftedRibbon SourceCurtainShiftedRadius SourceCurtainPolarNeighborhood
open SeifertRadialPushIn (unitDirection unitDirection_smul_sphere norm_smul_sphere ClosedBall4)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem sourceCap_map_norm (p : CapSurface x) : ‖(sourceCap x d).map p‖=capRadialScale x d p := by
  rw [(sourceCap x d).formula]
  exact norm_smul_sphere _ (capRadialScale_pos x d p) _

theorem curtainPolarPoint_surface_direction (q : CurtainBallParameters x d) (p : CapSurface x)
    (r : ℝ) (hr : 0<r)
    (he : r • (sourceCapSphereEmbedding x d p:E4)=
      q.val.2 • (shiftedRibbonHomeomorph x d q.val.1:E4)) :
    r=q.val.2 ∧ sourceCapSphereEmbedding x d p=shiftedRibbonHomeomorph x d q.val.1 := by
  have hnorm := congrArg norm he
  rw [norm_smul_sphere r hr,norm_smul_sphere q.val.2 (curtainBallParameter_radius_pos x d q)] at hnorm
  have hdir := congrArg unitDirection he
  rw [unitDirection_smul_sphere r hr,
    unitDirection_smul_sphere q.val.2 (curtainBallParameter_radius_pos x d q)] at hdir
  exact ⟨hnorm,hdir⟩

theorem curtainBallCoordinates_divisor_iff (q : CurtainBallParameters x d) :
    ((curtainBallCoordinates x d).symm q).val.val∈sourceCapDivisor x d ↔
      q.val.1.2=0 ∧ q.val.2=shiftedCapRadius x d q.val.1.1 := by
  rw [curtainBallCoordinates_inverse_value]
  constructor
  · rintro ⟨p,hp⟩
    have hp' : capRadialScale x d p • (sourceCapSphereEmbedding x d p:E4)=
        q.val.2 • (shiftedRibbonHomeomorph x d q.val.1:E4) := by
      rw [(sourceCap x d).formula] at hp
      exact hp
    have hdir := curtainPolarPoint_surface_direction x d q p _ (capRadialScale_pos x d p) hp'
    have hF := (shiftedRibbonHomeomorph_whole_surface_iff x d q.val.1 q.property.1).mp
      ⟨p,hdir.2⟩
    have hz : q.val.1=(q.val.1.1,0) := Prod.ext rfl hF.1
    have hshift : sphereBoundaryShift x d (sourceCapSphereEmbedding x d q.val.1.1)=
        sourceCapSphereEmbedding x d p := by
      rw [←shiftedRibbonHomeomorph_zero x d q.val.1.1,←hz]
      exact hdir.2.symm
    exact ⟨hF.1,hdir.1.symm.trans (shiftedCapRadius_matches_original x d _ p hshift).symm⟩
  · rintro ⟨hb,hr⟩
    have hret : shiftedCapRadius x d q.val.1.1≤1 := hr ▸ q.property.2.2
    obtain ⟨p,hp⟩ := (shiftedCapRadius_retained_iff x d q.val.1.1).mpr hret
    have hs := shiftedCapRadius_matches_original x d q.val.1.1 p hp.symm
    refine ⟨p,?_⟩
    rw [(sourceCap x d).formula]
    change capRadialScale x d p • (sourceCapSphereEmbedding x d p:E4)=
      q.val.2 • (shiftedRibbonHomeomorph x d q.val.1:E4)
    have hz : q.val.1=(q.val.1.1,0) := Prod.ext rfl hb
    rw [hz,shiftedRibbonHomeomorph_zero,hr,hs,hp]

theorem curtainBallCoordinates_curtain_iff (q : CurtainBallParameters x d) :
    ((curtainBallCoordinates x d).symm q).val.val∈sourceRadialCurtain x d ↔
      q.val.1.2=0 ∧ shiftedCapRadius x d q.val.1.1≤q.val.2 := by
  rw [curtainBallCoordinates_inverse_value,sourceRadialCurtain_mem_iff]
  constructor
  · rintro ⟨p,r,hl,hu,he⟩
    have hdir := curtainPolarPoint_surface_direction x d q p r
      ((capRadialScale_pos x d p).trans_le hl) he
    have hF := (shiftedRibbonHomeomorph_whole_surface_iff x d q.val.1 q.property.1).mp
      ⟨p,hdir.2⟩
    have hz : q.val.1=(q.val.1.1,0) := Prod.ext rfl hF.1
    have hshift : sphereBoundaryShift x d (sourceCapSphereEmbedding x d q.val.1.1)=
        sourceCapSphereEmbedding x d p := by
      rw [←shiftedRibbonHomeomorph_zero x d q.val.1.1,←hz]
      exact hdir.2.symm
    refine ⟨hF.1,?_⟩
    rw [shiftedCapRadius_matches_original x d _ p hshift,←hdir.1]
    exact hl
  · rintro ⟨hb,hr⟩
    obtain ⟨p,hp⟩ := (shiftedCapRadius_retained_iff x d q.val.1.1).mpr (hr.trans q.property.2.2)
    have hs := shiftedCapRadius_matches_original x d q.val.1.1 p hp.symm
    refine ⟨p,q.val.2,hs ▸ hr,q.property.2.2,?_⟩
    have hz : q.val.1=(q.val.1.1,0) := Prod.ext rfl hb
    rw [hz,shiftedRibbonHomeomorph_zero,hp]

def curtainComplexNormal (q : CurtainGlobalPolarModel x) : ℂ :=
  ⟨q.2-shiftedCapRadius x d q.1.1,q.1.2⟩

theorem curtainComplexNormal_continuous : Continuous (curtainComplexNormal x d) := by
  have he : curtainComplexNormal x d=(fun q : CurtainGlobalPolarModel x=>
      ((q.2-shiftedCapRadius x d q.1.1:ℝ):ℂ)+(q.1.2:ℂ)*Complex.I) := by
    funext q
    apply Complex.ext <;> simp [curtainComplexNormal]
  rw [he]
  exact (Complex.continuous_ofReal.comp
    (continuous_snd.sub ((shiftedCapRadius_continuous x d).comp continuous_fst.fst))).add
    ((Complex.continuous_ofReal.comp continuous_fst.snd).mul continuous_const)

@[simp] theorem curtainComplexNormal_re (q : CurtainGlobalPolarModel x) :
    (curtainComplexNormal x d q).re=q.2-shiftedCapRadius x d q.1.1 := rfl

@[simp] theorem curtainComplexNormal_im (q : CurtainGlobalPolarModel x) :
    (curtainComplexNormal x d q).im=q.1.2 := rfl

theorem curtainBallCoordinates_normal_zero_iff (q : CurtainBallParameters x d) :
    curtainComplexNormal x d q.val=0 ↔
      ((curtainBallCoordinates x d).symm q).val.val∈sourceCapDivisor x d := by
  rw [curtainBallCoordinates_divisor_iff]
  constructor
  · intro h
    exact ⟨congrArg Complex.im h,sub_eq_zero.mp (congrArg Complex.re h)⟩
  · rintro ⟨hb,hr⟩
    apply Complex.ext
    · change q.val.2-shiftedCapRadius x d q.val.1.1=0
      exact sub_eq_zero.mpr hr
    · exact hb

theorem curtainBallCoordinates_real_cut_iff (q : CurtainBallParameters x d) :
    ((curtainComplexNormal x d q.val).im=0 ∧ 0≤(curtainComplexNormal x d q.val).re) ↔
      ((curtainBallCoordinates x d).symm q).val.val∈sourceRadialCurtain x d := by
  rw [curtainBallCoordinates_curtain_iff]
  exact and_congr Iff.rfl sub_nonneg

theorem curtainBallCoordinates_slit_iff (q : CurtainBallParameters x d) :
    ((curtainBallCoordinates x d).symm q).val.val∉sourceRadialCurtain x d ↔
      q.val.1.2≠0 ∨ q.val.2<shiftedCapRadius x d q.val.1.1 := by
  rw [curtainBallCoordinates_curtain_iff,not_and_or,not_le]

#print axioms curtainBallCoordinates_divisor_iff
#print axioms curtainBallCoordinates_curtain_iff
#print axioms curtainBallCoordinates_real_cut_iff
end KnotHolonomy.ContractRevision20261109.SourceCurtainGlobalWedge
