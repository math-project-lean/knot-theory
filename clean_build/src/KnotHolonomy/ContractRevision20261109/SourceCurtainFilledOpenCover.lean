import KnotHolonomy.ContractRevision20261109.SourceCurtainGlobalWedge
import KnotHolonomy.ContractRevision20261109.SourceCapFilledSlitHomology

/-!
The actual open cover of the SAME filled cap: U is the previously constructed
entire slit preimage, and V is the inverse image of the newly constructed
whole-curtain neighborhood. This module supplies the actual cover and all
base coordinates, not the still-required lifted deformation retractions.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceCurtainFilledOpenCover
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapRadialCurtain SourceCurtainTrimmedBase SourceCurtainShiftedRibbon
open SourceCurtainShiftedRadius SourceCurtainPolarNeighborhood SourceCurtainGlobalWedge
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledSlitHomology SourceActualCapMembraneCycle
open SeifertRadialPushIn (ClosedBall4)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def curtainFilledNeighborhood (n : ℕ) : Set (CapFilledCarrier x d n) :=
  capBranchedProjection x d n ⁻¹' curtainBallNeighborhood x d

theorem curtainFilledNeighborhood_isOpen (n : ℕ) : IsOpen (curtainFilledNeighborhood x d n) :=
  (curtainBallNeighborhood_isOpen x d).preimage (capBranchedProjection_continuous x d n)

theorem curtainFilledNeighborhood_contains_axis (n : ℕ) (p : CapSurface x) :
    capBranchInclusion x d n p∈curtainFilledNeighborhood x d n :=
  curtainBallNeighborhood_contains_curtain x d _ (sourceCapDivisor_subset_curtain x d ⟨p,rfl⟩)

/-- U and V are actual open subsets of the unchanged filled carrier. V contains
all of the entire curtain, and is not substituted by a small branch tube. -/
theorem curtainFilledNeighborhood_cover (n : ℕ) :
    capFilledSlitSet x d n ∪ curtainFilledNeighborhood x d n=univ := by
  apply eq_univ_of_forall
  intro z
  by_cases h : (capBranchedProjection x d n z).val∈sourceRadialCurtain x d
  · exact Or.inr (curtainBallNeighborhood_contains_curtain x d _ h)
  · exact Or.inl ((capFilledSlitSet_projection_iff x d n z).mpr h)

def curtainFilledBase (n : ℕ) : C(curtainFilledNeighborhood x d n,curtainBallNeighborhood x d) where
  toFun z := ⟨capBranchedProjection x d n z.val,z.property⟩
  continuous_toFun := ((capBranchedProjection_continuous x d n).comp continuous_subtype_val).subtype_mk _

def curtainFilledCoordinates (n : ℕ) :
    C(curtainFilledNeighborhood x d n,CurtainBallParameters x d) :=
  ⟨fun z=>curtainBallCoordinates x d (curtainFilledBase x d n z),
    (curtainBallCoordinates x d).continuous.comp (curtainFilledBase x d n).continuous⟩

theorem curtainFilledCoordinates_readback (n : ℕ) (z : curtainFilledNeighborhood x d n) :
    ((curtainBallCoordinates x d).symm (curtainFilledCoordinates x d n z)).val.val=
      (capBranchedProjection x d n z.val).val :=
  congrArg (fun q : curtainBallNeighborhood x d=>q.val.val)
    ((curtainBallCoordinates x d).symm_apply_apply (curtainFilledBase x d n z))

def curtainAxisInNeighborhood (n : ℕ) (hn : 0<n) : C(CapSurface x,curtainFilledNeighborhood x d n) where
  toFun p := ⟨capBranchInclusion x d n p,curtainFilledNeighborhood_contains_axis x d n p⟩
  continuous_toFun := (capBranchInclusion_continuous x d n hn).subtype_mk _

theorem curtainFilledCoordinates_axis (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    (curtainFilledCoordinates x d n (curtainAxisInNeighborhood x d n hn p)).val=
      ((shiftedOriginalParameter x d p,0),capRadialScale x d p) := by
  change curtainGlobalPolar x d ((sourceCap x d).map p)=_
  rw [(sourceCap x d).formula]
  exact curtainGlobalPolar_curtain_parameter x d p _ (capRadialScale_pos x d p)

theorem curtainFilledCoordinates_slit_iff (n : ℕ) (z : curtainFilledNeighborhood x d n) :
    z.val∈capFilledSlitSet x d n ↔
      (curtainFilledCoordinates x d n z).val.1.2≠0 ∨
      (curtainFilledCoordinates x d n z).val.2<
        shiftedCapRadius x d (curtainFilledCoordinates x d n z).val.1.1 := by
  rw [capFilledSlitSet_projection_iff]
  have h := curtainBallCoordinates_slit_iff x d (curtainFilledCoordinates x d n z)
  rw [curtainFilledCoordinates_readback] at h
  exact h

theorem curtainFilledCoordinates_branch_iff (n : ℕ) (z : curtainFilledNeighborhood x d n) :
    z.val∈range (capBranchInclusion x d n) ↔
      (curtainFilledCoordinates x d n z).val.1.2=0 ∧
      (curtainFilledCoordinates x d n z).val.2=
        shiftedCapRadius x d (curtainFilledCoordinates x d n z).val.1.1 := by
  rw [←capBranchedProjection_divisor_iff]
  have h := curtainBallCoordinates_divisor_iff x d (curtainFilledCoordinates x d n z)
  rw [curtainFilledCoordinates_readback] at h
  exact h

#print axioms curtainFilledNeighborhood_cover
#print axioms curtainFilledCoordinates_axis
#print axioms curtainFilledCoordinates_slit_iff
end KnotHolonomy.ContractRevision20261109.SourceCurtainFilledOpenCover
