import KnotHolonomy.ContractRevision20261109.SourceActualCapPairCollar

/-!
The genuine positive, interior half of the SOURCE pair collar.  Both open
submanifolds are given by their actual subsets, with the inherited smooth
structures; the cap is not cast to an immersed-disk completion.  Points of
the cap divisor are included.  No metric or uniformizing-cover comparison
is asserted by this ordinary smooth construction.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorCollar
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SeifertRadialPushIn (ballDefiner ballDefiner_contDiff)
open SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity
open SourceActualCapSphereCollar SourceActualCapPairCollar

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capInteriorParameterOpen : TopologicalSpace.Opens (S3 × ℝ) :=
  ⟨{p | p.2∈Ioo (0 : ℝ) (capFlowWidth x d)}, isOpen_Ioo.preimage continuous_snd⟩

def capInteriorCollarOpen : TopologicalSpace.Opens E4 :=
  ⟨(capSphereCollar x d).target ∩ {y | 0<ballDefiner y},
    (capSphereCollar x d).open_target.inter
      (isOpen_Ioi.preimage ballDefiner_contDiff.continuous)⟩

theorem capInteriorParameter_full (p : capInteriorParameterOpen x d) :
    p.val∈(capSphereCollar x d).source :=
  ⟨(neg_neg_of_pos (actualCapSphereFlowData x d).width_pos).trans p.property.1,
    p.property.2⟩

def capInteriorCollarMap (p : capInteriorParameterOpen x d) : capInteriorCollarOpen x d :=
  ⟨capSphereCollar x d p.val, (capSphereCollar x d).map_source (capInteriorParameter_full x d p), by
    change 0<ballDefiner (capSphereTimeMap x d p.val)
    rw [capSphereTimeMap_time x d p.val (capInteriorParameter_full x d p)]
    exact p.property.1⟩

def capInteriorCollarInverse (y : capInteriorCollarOpen x d) : capInteriorParameterOpen x d :=
  ⟨(capSphereCollar x d).symm y.val, by
    refine ⟨?_,((capSphereCollar x d).map_target y.property.1).2⟩
    rw [capSphereCollar_inverse_time x d y.val y.property.1]
    exact y.property.2⟩

theorem capInteriorCollarMap_smooth :
    ContMDiff SphereTimeModel 𝓘(ℝ,E4) ∞ (capInteriorCollarMap x d) := by
  apply (ContMDiff.subtypeVal_comp_iff (capInteriorCollarOpen x d) _).mp
  exact (capSphereTimeMap_contMDiff x d).comp contMDiff_subtype_val

theorem capInteriorCollarInverse_smooth :
    ContMDiff 𝓘(ℝ,E4) SphereTimeModel ∞ (capInteriorCollarInverse x d) := by
  apply (ContMDiff.subtypeVal_comp_iff (capInteriorParameterOpen x d) _).mp
  exact (capSphereCollar x d).contMDiffOn_invFun.comp_contMDiff
    contMDiff_subtype_val (fun y => y.property.1)

/-- The same actual sphere/time collar, restricted to positive time. -/
def capInteriorCollarDiffeomorph :
    Diffeomorph SphereTimeModel 𝓘(ℝ,E4)
      (capInteriorParameterOpen x d) (capInteriorCollarOpen x d) ∞ where
  toEquiv :=
    { toFun := capInteriorCollarMap x d
      invFun := capInteriorCollarInverse x d
      left_inv := fun p => Subtype.ext
        ((capSphereCollar x d).left_inv (capInteriorParameter_full x d p))
      right_inv := fun y => Subtype.ext ((capSphereCollar x d).right_inv y.property.1) }
  contMDiff_toFun := capInteriorCollarMap_smooth x d
  contMDiff_invFun := capInteriorCollarInverse_smooth x d

@[simp] theorem capInteriorCollarDiffeomorph_apply (p : capInteriorParameterOpen x d) :
    (capInteriorCollarDiffeomorph x d p).val=capSphereTimeMap x d p.val := rfl

@[simp] theorem capInteriorCollarDiffeomorph_inverse (y : capInteriorCollarOpen x d) :
    ((capInteriorCollarDiffeomorph x d).symm y).val=(capSphereCollar x d).symm y.val := rfl

theorem capInteriorCollar_time (y : capInteriorCollarOpen x d) :
    (((capInteriorCollarDiffeomorph x d).symm y).val).2=ballDefiner y.val :=
  capSphereCollar_inverse_time x d y.val y.property.1

theorem capInteriorCollar_inside_ball (y : capInteriorCollarOpen x d) :
    y.val∈ball (0 : E4) 1 := by
  rw [mem_ball_zero_iff]
  have hpos := y.property.2
  change 0<ballDefiner y.val at hpos
  rw [ballDefiner,real_inner_self_eq_norm_sq] at hpos
  have hn := norm_nonneg y.val
  nlinarith

/-- This is the literal SOURCE knot, with the entire divisor retained. -/
theorem capInteriorCollar_divisor_iff (p : capInteriorParameterOpen x d) :
    (capInteriorCollarDiffeomorph x d p).val∈sourceCapDivisor x d ↔
      p.val.1∈range d.representative := by
  change capSphereCollar x d p.val∈sourceCapDivisor x d ↔ _
  rw [capSphereCollar_pair_readback x d p.val (capInteriorParameter_full x d p)]
  exact and_iff_left p.property.1.le

theorem capInteriorCollar_inverse_divisor_iff (y : capInteriorCollarOpen x d) :
    y.val∈sourceCapDivisor x d ↔
      (((capInteriorCollarDiffeomorph x d).symm y).val).1∈range d.representative := by
  have h := capInteriorCollar_divisor_iff x d ((capInteriorCollarDiffeomorph x d).symm y)
  rw [Diffeomorph.apply_symm_apply] at h
  exact h

#print axioms capInteriorCollarDiffeomorph
#print axioms capInteriorCollar_inside_ball
#print axioms capInteriorCollar_inverse_divisor_iff
end KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorCollar
