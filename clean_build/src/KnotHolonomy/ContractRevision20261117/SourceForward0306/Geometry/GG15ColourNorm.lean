import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15ActualGram

/- Actual GG15 production starting point, not GG15 completion. This constructs
the native sequential candidate and consumes its actual original-B stage ODE.
Zero curvature, commuting the remaining derivatives, and all-direction
parallelism are NOT assumed or asserted here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDAdjoint
local instance colourNormEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance colourNormEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


/- Exact existing original Frobenius Hilbert instance confirmed by metadata.
No norm or metric is changed in this producer. -/
private theorem actualColour_inner_self (u : AdjointModel) :
    inner ℝ u u = ‖u‖^2 := real_inner_self_eq_norm_sq u

set_option maxHeartbeats 200000 in
theorem actual_native_identity_frame_norm
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (x : Model 4)
    (hx : x ∈ fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius)
    (u : AdjointModel) :
    ‖nativeFourCoordinateFrame S hS p z (x,ContinuousLinearMap.id ℝ AdjointModel) u‖ = ‖u‖ := by
  have h := actual_native_frame_inner S hS p z hz (ContinuousLinearMap.id ℝ AdjointModel) x hx u u
  rw [actualColour_inner_self,actualColour_inner_self] at h
  simp only [ContinuousLinearMap.id_apply] at h
  nlinarith [norm_nonneg u,
    norm_nonneg (nativeFourCoordinateFrame S hS p z (x,ContinuousLinearMap.id ℝ AdjointModel) u)]

/-- Actual pointwise Hilbert-colour isometry, not a supplied metric frame.
No claim of all-direction parallelism occurs in this unconditional producer. -/
def nativeReferenceColourIsometry
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (x : Model 4)
    (hx : x ∈ fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius) :
    AdjointModel →ₗᵢ[ℝ] AdjointModel where
  toLinearMap := (nativeFourCoordinateFrame S hS p z
    (x,ContinuousLinearMap.id ℝ AdjointModel)).toLinearMap
  norm_map' := actual_native_identity_frame_norm S hS p z hz x hx

def nativeReferenceColourEquiv
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (x : Model 4)
    (hx : x ∈ fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  LinearIsometryEquiv.ofSurjective (nativeReferenceColourIsometry S hS p z hz x hx)
    ((GG14Data.ofActual S hS p z hz).native_bijective x hx
      (ContinuousLinearEquiv.refl ℝ AdjointModel)).2


end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.nativeReferenceColourEquiv
