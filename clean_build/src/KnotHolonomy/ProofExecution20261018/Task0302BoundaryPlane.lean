import KnotHolonomy.ProofExecution20261018.Task0302StemRemoval

/-! The actual Bowl boundary and the original boundary arcs remain in the
ambient plane of coordinate 2, under every real raw normal time. These are
pointwise facts about the original generated normal, not Gauss degree values. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.BoundaryPlane
open KnotHolonomy.Handoff20261011
open TargetSeifertPairing
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine
open DoubleTwistSeifertPositiveBandSurface DoubleTwistSeifertNegativeBowl
open BowlConnector
variable (m : ℕ) (hm : 0 < m)

/-- Every point of the actual original Bowl boundary has ambient height zero. -/
theorem bowlBoundaryCircle_height_zero (z : Circle) :
    (bowlBoundaryCircle m hm z : DoubleTwistSeifertPositiveBandSurface.Space) 2 = 0 := by
  rw [bowlBoundaryCircle_ambient m hm z]
  rfl

/-- The actual generated positive unit normal has zero height along this
boundary, using its actual Bowl branch and its original normalization. -/
theorem bowlBoundaryCircle_normal_height_zero (z : Circle) :
    positiveUnitNormal m hm (bowlInclusion m hm (bowlBoundaryCircle m hm z)) 2 = 0 := by
  change positiveUnitNormalAmbient m hm
    (bowlBoundaryCircle m hm z : DoubleTwistSeifertPositiveBandSurface.Space) 2 = 0
  rw [positiveUnitNormalAmbient_eq_bowl m hm _ (bowlBoundaryCircle m hm z).property]
  simp [DoubleTwistSeifertPositiveBandSurface.normalized3,
    bowlOrientedNormalAmbient, bowlNormalAmbient, bowlBoundaryCircle_height_zero m hm z]

/-- Every real raw time preserves the actual boundary plane. In particular,
the original pushed clock uses this theorem at time -epsilon. -/
theorem bowlBoundaryCircle_rawNormalOffset_height_zero (ε : ℝ) (z : Circle) :
    rawNormalOffset m hm ε (bowlInclusion m hm (bowlBoundaryCircle m hm z)) 2 = 0 := by
  change (bowlBoundaryCircle m hm z : DoubleTwistSeifertPositiveBandSurface.Space) 2 +
    ε * positiveUnitNormal m hm (bowlInclusion m hm (bowlBoundaryCircle m hm z)) 2 = 0
  rw [bowlBoundaryCircle_height_zero m hm z,
    bowlBoundaryCircle_normal_height_zero m hm z]
  simp

/-- All original port-angle boundary arcs have zero ambient height, including
both closed endpoints and every original port pair. -/
theorem boundaryArc_height_zero (p e q d : Fin 2) (t : unitInterval) :
    (boundaryArc m hm p e q d t : DoubleTwistSeifertPositiveBandSurface.Space) 2 = 0 := by
  change (bowlBoundaryCircle m hm (Circle.exp _) :
    DoubleTwistSeifertPositiveBandSurface.Space) 2 = 0
  exact bowlBoundaryCircle_height_zero m hm _

/-- The unchanged positive generated normal has zero height along each
actual original port-angle boundary arc. -/
theorem boundaryArc_normal_height_zero (p e q d : Fin 2) (t : unitInterval) :
    positiveUnitNormal m hm (bowlInclusion m hm (boundaryArc m hm p e q d t)) 2 = 0 := by
  change positiveUnitNormal m hm
    (bowlInclusion m hm (bowlBoundaryCircle m hm (Circle.exp _))) 2 = 0
  exact bowlBoundaryCircle_normal_height_zero m hm _

/-- Every real raw time keeps every point of each actual boundary arc in the
same ambient plane; no epsilon admissibility or new normal is supplied. -/
theorem boundaryArc_rawNormalOffset_height_zero
    (ε : ℝ) (p e q d : Fin 2) (t : unitInterval) :
    rawNormalOffset m hm ε (bowlInclusion m hm (boundaryArc m hm p e q d t)) 2 = 0 := by
  change rawNormalOffset m hm ε
    (bowlInclusion m hm (bowlBoundaryCircle m hm (Circle.exp _))) 2 = 0
  exact bowlBoundaryCircle_rawNormalOffset_height_zero m hm ε _

#check bowlBoundaryCircle_height_zero
#check bowlBoundaryCircle_normal_height_zero
#check bowlBoundaryCircle_rawNormalOffset_height_zero
#check boundaryArc_height_zero
#check boundaryArc_normal_height_zero
#check boundaryArc_rawNormalOffset_height_zero
#print axioms bowlBoundaryCircle_height_zero
#print axioms bowlBoundaryCircle_normal_height_zero
#print axioms bowlBoundaryCircle_rawNormalOffset_height_zero
#print axioms boundaryArc_height_zero
#print axioms boundaryArc_normal_height_zero
#print axioms boundaryArc_rawNormalOffset_height_zero
#print bowlBoundaryCircle_normal_height_zero
#print bowlBoundaryCircle_rawNormalOffset_height_zero
#print boundaryArc_rawNormalOffset_height_zero
end KnotHolonomy.ProofExecution20261018.Task0302.BoundaryPlane
