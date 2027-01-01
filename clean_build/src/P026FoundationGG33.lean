import P026FoundationGG32
import P026ActualAxisCurvature

/-! The actual GG33 axis/PH03 boundary of original P026. The input curvature is
GG32's constructed original reference curvature, and its TT and oriented NN
fixedness is proved from GG32's full two-slot finite-deck covariance. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026AxisCurvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDSectors ASDGeometry
open KnotHolonomy.ContractRevision20261109
open SourceCliffordTrace SourceIdentityHeatCurvature SourceActualDeckCharacter SourceActualDeckCurvature
open P026Curvature Geometry.GG33Original Geometry.GG33Coordinates
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)

/-- Literal tangent/tangent slot of the GG32 alternating tensor. -/
def retainedTT (p : Completion.Surface d.disk) (z : Model 4) : AdjointModel :=
  retainedCurvature x d S hS p z ![coordinateBasis 0, coordinateBasis 1]

/-- Literal oriented normal/normal slot of the identical tensor. -/
def retainedNN (p : Completion.Surface d.disk) (z : Model 4) : AdjointModel :=
  retainedCurvature x d S hS p z ![coordinateBasis 2, coordinateBasis 3]

theorem retainedTT_fixed (p : Completion.Surface d.disk) (k : ℤ)
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion n (S.atlas.charts p).chart)
    (haxis : normalProjection z = 0) :
    (S.atlas.charts p).isotropy k (retainedTT x d S hS p z) = retainedTT x d S hS p z :=
  actual_axisTT_fixed S hS p k z hz haxis

theorem retainedNN_fixed (p : Completion.Surface d.disk) (k : ℤ)
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion n (S.atlas.charts p).chart)
    (haxis : normalProjection z = 0) :
    (S.atlas.charts p).isotropy k (retainedNN x d S hS p z) = retainedNN x d S hS p z :=
  actual_axisNN_fixed S hS p k z hz haxis

theorem retainedTT_six (p : Completion.Surface d.disk) (z : Model 4) :
    retainedTT x d S hS p z = retainedSixComponents x d S hS p z 0 := rfl

theorem retainedNN_six (p : Completion.Surface d.disk) (z : Model 4) :
    retainedNN x d S hS p z = retainedSixComponents x d S hS p z 3 := rfl

/-- Actual original E/C and actual proven fixed TT value enter the retained
lower-root similarity head, with the unchanged minus matrix entry. -/
theorem retainedTT_similarity (p : Completion.Surface d.disk)
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion n (S.atlas.charts p).chart)
    (haxis : normalProjection z = 0) :
    complexRootFrame * adjointComplex (retainedTT x d S hS p z) * complexRootInverse =
      rootScaledCurvature (-modelMatrix (retainedTT x d S hS p z) 0 0) :=
  actual_axis_curvature_similarity S.bundle (S.atlas.charts p)
    x.omega.property.1 x.omega.property.2 (retainedTT x d S hS p z)
    (retainedTT_fixed x d S hS p 1 z hz haxis)

theorem retainedNN_similarity (p : Completion.Surface d.disk)
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion n (S.atlas.charts p).chart)
    (haxis : normalProjection z = 0) :
    complexRootFrame * adjointComplex (retainedNN x d S hS p z) * complexRootInverse =
      rootScaledCurvature (-modelMatrix (retainedNN x d S hS p z) 0 0) :=
  actual_axis_curvature_similarity S.bundle (S.atlas.charts p)
    x.omega.property.1 x.omega.property.2 (retainedNN x d S hS p z)
    (retainedNN_fixed x d S hS p 1 z hz haxis)

/-- Actual PH03 port: positive 2ell and the same signed curvature value,
not a theorem about an arbitrary assumed fixed coefficient. -/
theorem PH03_retainedTT_character (p : Completion.Surface d.disk) (k : ℤ)
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion n (S.atlas.charts p).chart)
    (haxis : normalProjection z = 0) :
    Matrix.trace (nativeIsotropyComplex S.bundle (S.atlas.charts p) k *
      adjointComplex (retainedTT x d S hS p z)) =
      virtualCurvatureCharacter (2 * (S.atlas.charts p).ell) (angle n k)
        (-modelMatrix (retainedTT x d S hS p z) 0 0) :=
  actual_axis_curvature_character S.bundle (S.atlas.charts p)
    x.omega.property.1 x.omega.property.2 k (retainedTT x d S hS p z)
    (retainedTT_fixed x d S hS p 1 z hz haxis)

theorem PH03_retainedNN_character (p : Completion.Surface d.disk) (k : ℤ)
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion n (S.atlas.charts p).chart)
    (haxis : normalProjection z = 0) :
    Matrix.trace (nativeIsotropyComplex S.bundle (S.atlas.charts p) k *
      adjointComplex (retainedNN x d S hS p z)) =
      virtualCurvatureCharacter (2 * (S.atlas.charts p).ell) (angle n k)
        (-modelMatrix (retainedNN x d S hS p z) 0 0) :=
  actual_axis_curvature_character S.bundle (S.atlas.charts p)
    x.omega.property.1 x.omega.property.2 k (retainedNN x d S hS p z)
    (retainedNN_fixed x d S hS p 1 z hz haxis)

#print axioms retainedTT_fixed
#print axioms retainedNN_fixed
#print axioms PH03_retainedTT_character
#print axioms PH03_retainedNN_character
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026AxisCurvature
