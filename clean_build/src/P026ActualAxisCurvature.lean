import P026RetainedCurvature
import P026RecoveredCurvatureDeck
import P026AxisCoordinates
import P026AxisCharacterBindings

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG33Original
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors ASDGeometry
open KnotHolonomy.ContractRevision20261020 NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261109
open SourceCliffordTrace SourceIdentityHeatCurvature SourceActualDeckCharacter SourceActualDeckCurvature
open GG17 GG32Original GG32Deck GG33Coordinates GG33AxisAlgebra

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The actual TT value of the constructed original reference curvature. -/
def axisTT (p : Completion.Surface d) (z : Model 4) : AdjointModel :=
  retainedBilinear S hS p z (coordinateBasis 0) (coordinateBasis 1)

/-- The actual oriented NN value. The two normal vectors rotate individually. -/
def axisNN (p : Completion.Surface d) (z : Model 4) : AdjointModel :=
  retainedBilinear S hS p z (coordinateBasis 2) (coordinateBasis 3)

theorem axisTT_is_six_zero (p : Completion.Surface d) (z : Model 4) :
    axisTT S hS p z = retainedSix S hS p z 0 := rfl

theorem axisNN_is_six_five (p : Completion.Surface d) (z : Model 4) :
    axisNN S hS p z = retainedSix S hS p z 5 := rfl

/-- At an actual fixed axis point, this is the original full two-slot
covariance with its true differential, specialized rather than assumed. -/
theorem axis_covariance (p : Completion.Surface d) (k : ℤ)
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (haxis : normalProjection z = 0) (v w : Model 4) :
    (S.atlas.charts p).isotropy k (retainedBilinear S hS p z v w) =
      retainedBilinear S hS p z (deckCoordinateCLM nu k v) (deckCoordinateCLM nu k w) := by
  have h := actual_recovered_curvature_deck S hS p k z hz v w
  rw [deck_axis_fixed nu k z haxis] at h
  exact h.symm

/-- Fixedness of the actual TT curvature follows from fixed tangent vectors. -/
theorem actual_axisTT_fixed (p : Completion.Surface d) (k : ℤ)
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (haxis : normalProjection z = 0) :
    (S.atlas.charts p).isotropy k (axisTT S hS p z) = axisTT S hS p z :=
  tangent_pair_fixed (retainedBilinear S hS p z) ((S.atlas.charts p).isotropy k)
    (deckCoordinateCLM nu k) (axis_covariance S hS p k z hz haxis)
    (coordinateBasis 0) (coordinateBasis 1)
    (coordinateBasis_tangent_zero nu k) (coordinateBasis_tangent_one nu k)

/-- Fixedness of the actual NN curvature uses alternating bilinearity and
determinant one of the original rotation, not fixedness of either normal. -/
theorem actual_axisNN_fixed (p : Completion.Surface d) (k : ℤ)
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (haxis : normalProjection z = 0) :
    (S.atlas.charts p).isotropy k (axisNN S hS p z) = axisNN S hS p z :=
  oriented_normal_pair_fixed (retainedBilinear S hS p z) ((S.atlas.charts p).isotropy k)
    (deckCoordinateCLM nu k) (axis_covariance S hS p k z hz haxis)
    (coordinateBasis 2) (coordinateBasis 3)
    (retainedBilinear_self S hS p z _) (retainedBilinear_self S hS p z _)
    (retainedBilinear_swap S hS p z _ _)
    (deckCircle nu k : ℂ).re (deckCircle nu k : ℂ).im
    (-(deckCircle nu k : ℂ).im) (deckCircle nu k : ℂ).re
    (coordinateBasis_normal_two nu k) (coordinateBasis_normal_three nu k)
    (normal_rotation_determinant_one nu k)

variable (h0 : 0 < omega) (hhalf : omega < 1 / 2)
include h0 hhalf

/-- Literal original lower-root similarity, applied to the actual TT slot. -/
theorem actual_axisTT_lower_root_similarity (p : Completion.Surface d)
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (haxis : normalProjection z = 0) :
    complexRootFrame * adjointComplex (axisTT S hS p z) * complexRootInverse =
      rootScaledCurvature (-modelMatrix (axisTT S hS p z) 0 0) :=
  actual_axis_curvature_similarity S.bundle (S.atlas.charts p) h0 hhalf
    (axisTT S hS p z) (actual_axisTT_fixed S hS p 1 z hz haxis)

/-- Literal original lower-root similarity, applied to the actual NN slot. -/
theorem actual_axisNN_lower_root_similarity (p : Completion.Surface d)
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (haxis : normalProjection z = 0) :
    complexRootFrame * adjointComplex (axisNN S hS p z) * complexRootInverse =
      rootScaledCurvature (-modelMatrix (axisNN S hS p z) 0 0) :=
  actual_axis_curvature_similarity S.bundle (S.atlas.charts p) h0 hhalf
    (axisNN S hS p z) (actual_axisNN_fixed S hS p 1 z hz haxis)

/-- Actual PH03 boundary: positive 2ell and unchanged physical lower-root
coefficient, supplied by TT fixedness already proved from the same curvature. -/
theorem actual_axisTT_character (p : Completion.Surface d) (k : ℤ)
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (haxis : normalProjection z = 0) :
    Matrix.trace (nativeIsotropyComplex S.bundle (S.atlas.charts p) k * adjointComplex (axisTT S hS p z)) =
      virtualCurvatureCharacter (2 * (S.atlas.charts p).ell) (SourceActualDeckCharacter.angle nu k)
        (-modelMatrix (axisTT S hS p z) 0 0) :=
  actual_axis_curvature_character S.bundle (S.atlas.charts p) h0 hhalf k
    (axisTT S hS p z) (actual_axisTT_fixed S hS p 1 z hz haxis)

/-- Same actual PH03 boundary for the oriented normal pair. -/
theorem actual_axisNN_character (p : Completion.Surface d) (k : ℤ)
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (haxis : normalProjection z = 0) :
    Matrix.trace (nativeIsotropyComplex S.bundle (S.atlas.charts p) k * adjointComplex (axisNN S hS p z)) =
      virtualCurvatureCharacter (2 * (S.atlas.charts p).ell) (SourceActualDeckCharacter.angle nu k)
        (-modelMatrix (axisNN S hS p z) 0 0) :=
  actual_axis_curvature_character S.bundle (S.atlas.charts p) h0 hhalf k
    (axisNN S hS p z) (actual_axisNN_fixed S hS p 1 z hz haxis)

#print axioms actual_axisTT_fixed
#print axioms actual_axisNN_fixed
#print axioms actual_axisTT_character
#print axioms actual_axisNN_character
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG33Original
