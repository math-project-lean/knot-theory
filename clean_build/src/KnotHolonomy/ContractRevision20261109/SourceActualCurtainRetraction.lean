import KnotHolonomy.ContractRevision20261109.SourceActualCurtainCoordinates

/-! Strong deformation retraction of the SAME actual curtain onto the
SAME original pushed-in cap. The exact degenerate parameter intervals
are preserved at every time; no product replacement is made. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function Topology Manifold Metric
open scoped Topology Manifold ContDiff InnerProductSpace unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceActualCurtainRetraction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapRadialCurtain
open SourceActualCurtainCoordinates
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def curtainRadialHomotopy (t : I) (p : CurtainParameters x d) : ℝ :=
  (1-(t:ℝ))*(p.val.2:ℝ)+(t:ℝ)*capRadialScale x d p.val.1

theorem curtainRadialHomotopy_bounds (t : I) (p : CurtainParameters x d) :
    capRadialScale x d p.val.1≤curtainRadialHomotopy x d t p ∧
      curtainRadialHomotopy x d t p≤1 := by
  have hp : capRadialScale x d p.val.1≤(p.val.2:ℝ) := p.property
  have ht0 := t.property.1
  have ht1 := t.property.2
  have hr1 := p.val.2.property.2
  have hl1 := (capRadialScale_bounds x d p.val.1).2
  dsimp only [curtainRadialHomotopy]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hp)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hr1),
      mul_nonneg ht0 (sub_nonneg.mpr hl1)]

def curtainParameterDeform (tp : I × CurtainParameters x d) : CurtainParameters x d :=
  ⟨(tp.2.val.1,⟨curtainRadialHomotopy x d tp.1 tp.2,
    ⟨(capRadialScale_pos x d tp.2.val.1).le.trans (curtainRadialHomotopy_bounds x d tp.1 tp.2).1,
      (curtainRadialHomotopy_bounds x d tp.1 tp.2).2⟩⟩),by
    exact (curtainRadialHomotopy_bounds x d tp.1 tp.2).1⟩

theorem curtainParameterDeform_continuous : Continuous (curtainParameterDeform x d) := by
  have ht : Continuous (fun tp : I × CurtainParameters x d => (tp.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hp : Continuous (fun tp : I × CurtainParameters x d => tp.2.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hr : Continuous (fun tp : I × CurtainParameters x d => (tp.2.val.2:ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  have hR : Continuous (fun tp : I × CurtainParameters x d => curtainRadialHomotopy x d tp.1 tp.2) :=
    ((continuous_const.sub ht).mul hr).add
    (ht.mul ((capRadialScale_continuous x d).comp hp))
  exact (hp.prodMk (hR.subtype_mk _)).subtype_mk _

theorem curtainParameterDeform_zero (p : CurtainParameters x d) :
    curtainParameterDeform x d (0,p)=p := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (1-(0:ℝ))*(p.val.2:ℝ)+(0:ℝ)*capRadialScale x d p.val.1=(p.val.2:ℝ)
    ring

theorem curtainParameterDeform_one (p : CurtainParameters x d) :
    curtainParameterDeform x d (1,p)=curtainLowerParameter x d p.val.1 := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (1-(1:ℝ))*(p.val.2:ℝ)+(1:ℝ)*capRadialScale x d p.val.1=capRadialScale x d p.val.1
    ring

theorem curtainParameterDeform_lower (t : I) (p : CurtainSurface x) :
    curtainParameterDeform x d (t,curtainLowerParameter x d p)=curtainLowerParameter x d p := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (1-(t:ℝ))*capRadialScale x d p+(t:ℝ)*capRadialScale x d p=capRadialScale x d p
    ring

def curtainCapInclusion : C(CurtainSurface x, CurtainSpace x d) where
  toFun p := curtainCoordinates x d (curtainLowerParameter x d p)
  continuous_toFun := (curtainCoordinates x d).continuous.comp (curtainLowerParameter_continuous x d)

theorem curtainCapInclusion_value (p : CurtainSurface x) :
    (curtainCapInclusion x d p).val=(sourceCap x d).map p := curtainCoordinates_lower_value x d p

def curtainProjection : C(CurtainSpace x d, CurtainSurface x) where
  toFun q := ((curtainCoordinates x d).symm q).val.1
  continuous_toFun := continuous_fst.comp
    (continuous_subtype_val.comp (curtainCoordinates x d).symm.continuous)

theorem curtainProjection_inclusion (p : CurtainSurface x) :
    curtainProjection x d (curtainCapInclusion x d p)=p := by
  change ((curtainCoordinates x d).symm (curtainCoordinates x d (curtainLowerParameter x d p))).val.1=p
  rw [(curtainCoordinates x d).symm_apply_apply]
  rfl

def curtainDeformation : (ContinuousMap.id (CurtainSpace x d)).Homotopy
    ((curtainCapInclusion x d).comp (curtainProjection x d)) where
  toFun tq := curtainCoordinates x d
    (curtainParameterDeform x d (tq.1,(curtainCoordinates x d).symm tq.2))
  continuous_toFun := (curtainCoordinates x d).continuous.comp
    ((curtainParameterDeform_continuous x d).comp
      (continuous_fst.prodMk ((curtainCoordinates x d).symm.continuous.comp continuous_snd)))
  map_zero_left q := by
    change curtainCoordinates x d (curtainParameterDeform x d (0,(curtainCoordinates x d).symm q))=q
    rw [curtainParameterDeform_zero,(curtainCoordinates x d).apply_symm_apply]
  map_one_left q := by
    change curtainCoordinates x d (curtainParameterDeform x d (1,(curtainCoordinates x d).symm q))=
      curtainCoordinates x d (curtainLowerParameter x d ((curtainCoordinates x d).symm q).val.1)
    rw [curtainParameterDeform_one]

theorem curtainDeformation_inclusion_fixed (t : I) (p : CurtainSurface x) :
    curtainDeformation x d (t,curtainCapInclusion x d p)=curtainCapInclusion x d p := by
  change curtainCoordinates x d (curtainParameterDeform x d
    (t,(curtainCoordinates x d).symm (curtainCoordinates x d (curtainLowerParameter x d p))))=
      curtainCoordinates x d (curtainLowerParameter x d p)
  rw [(curtainCoordinates x d).symm_apply_apply,curtainParameterDeform_lower]

theorem curtainDeformation_cap_fixed (t : I) (q : CurtainSpace x d)
    (hq : q.val ∈ sourceCapDivisor x d) : curtainDeformation x d (t,q)=q := by
  obtain ⟨p,hp⟩ := hq
  have he : curtainCapInclusion x d p=q := Subtype.ext ((curtainCapInclusion_value x d p).trans hp)
  rw [←he]
  exact curtainDeformation_inclusion_fixed x d t p

abbrev ActualCapSpace := sourceCapDivisor x d

def curtainActualCapInclusion : C(ActualCapSpace x d, CurtainSpace x d) where
  toFun q := ⟨q.val,sourceCapDivisor_subset_curtain x d q.property⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def curtainRetraction : C(CurtainSpace x d, ActualCapSpace x d) where
  toFun q := ⟨(sourceCap x d).map (curtainProjection x d q),mem_range_self _⟩
  continuous_toFun := ((sourceCap x d).map.contMDiff.continuous.comp
    (curtainProjection x d).continuous).subtype_mk _

theorem curtainRetraction_value (q : CurtainSpace x d) :
    (curtainRetraction x d q).val=(sourceCap x d).map (curtainProjection x d q) := rfl

theorem curtainDeformation_end_actual (q : CurtainSpace x d) :
    curtainDeformation x d (1,q)=curtainActualCapInclusion x d (curtainRetraction x d q) := by
  have h : curtainDeformation x d (1,q)=curtainCapInclusion x d (curtainProjection x d q) :=
    (curtainDeformation x d).map_one_left q
  exact h.trans (Subtype.ext (curtainCapInclusion_value x d (curtainProjection x d q)))

theorem curtainRetraction_leftInverse :
    LeftInverse (curtainRetraction x d) (curtainActualCapInclusion x d) := by
  intro q
  apply Subtype.ext
  have h := (curtainDeformation_end_actual x d (curtainActualCapInclusion x d q)).symm.trans
    (curtainDeformation_cap_fixed x d 1 (curtainActualCapInclusion x d q) q.property)
  exact congrArg (fun z : CurtainSpace x d => z.val) h

def curtainActualDeformationRetraction : (ContinuousMap.id (CurtainSpace x d)).Homotopy
    ((curtainActualCapInclusion x d).comp (curtainRetraction x d)) where
  toFun := curtainDeformation x d
  continuous_toFun := (curtainDeformation x d).continuous
  map_zero_left := (curtainDeformation x d).map_zero_left
  map_one_left := curtainDeformation_end_actual x d

def curtainHomotopyEquivActualCap : ContinuousMap.HomotopyEquiv (CurtainSpace x d) (ActualCapSpace x d) where
  toFun := curtainRetraction x d
  invFun := curtainActualCapInclusion x d
  left_inv := ⟨(curtainActualDeformationRetraction x d).symm⟩
  right_inv := by
    have h : (curtainRetraction x d).comp (curtainActualCapInclusion x d)=
        ContinuousMap.id (ActualCapSpace x d) := by
      apply ContinuousMap.ext
      exact curtainRetraction_leftInverse x d
    rw [h]

#print axioms curtainParameterDeform_continuous
#print axioms curtainDeformation_cap_fixed
#print axioms curtainRetraction_leftInverse
#print axioms curtainActualDeformationRetraction
#print axioms curtainHomotopyEquivActualCap
end KnotHolonomy.ContractRevision20261109.SourceActualCurtainRetraction
