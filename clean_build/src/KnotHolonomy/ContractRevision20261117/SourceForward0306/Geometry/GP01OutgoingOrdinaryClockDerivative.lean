import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01ActualAttachmentParameterSmooth
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalPositive
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapSphereCoordinates SourceActualCapSphereRegularity
open KnotHolonomy.Geometry.SeifertRadialPushIn (ballDefiner)
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local instance : Fact (Module.finrank ℝ V4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩

theorem ordinaryBallDefiner_derivative (y w : V4) :
    fderiv ℝ ballDefiner y w = -2 * inner ℝ y w := by
  have h := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
  have h' := (hasFDerivAt_const (1 : ℝ) y).sub h
  change HasFDerivAt (fun q : V4 => 1 - inner ℝ q q) _ y at h'
  change fderiv ℝ (fun q : V4 => 1 - inner ℝ q q) y w = _
  rw [h'.fderiv]
  simp [fderivInnerCLM,real_inner_comm]
  ring

/-- The derivative detects the original ordinary clock, including the actual
divisor. A positive time vector has strictly inward radial component. -/
theorem actualOutgoingClock_radialComponent
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : S3 × ℝ)
    (hp : p ∈ capSphereTimeDomain x d) (v : TangentSpace EndModel p) :
    inner ℝ (capSphereTimeMap x d p)
        (mfderiv EndModel 𝓘(ℝ,V4) (capSphereTimeMap x d) p v) = -v.2 / 2 := by
  have h := capSphereTimeMap_time_derivative x d p hp v
  rw [ordinaryBallDefiner_derivative] at h
  change -2 * inner ℝ (capSphereTimeMap x d p)
    (mfderiv EndModel 𝓘(ℝ,V4) (capSphereTimeMap x d) p v) = v.2 at h
  linarith

theorem actualOutgoingClock_zero (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : S3) :
    capSphereTimeMap x d (p,0) = p.val :=
  (actualCapSphereFlowData x d).zero p.val

/-- On the seam at ordinary time zero, the spatial block is literally the
differential of the original unit sphere inclusion. -/
theorem actualOutgoingClock_zero_spatialDerivative
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : S3)
    (v : TangentSpace (𝓡 3) p) :
    mfderiv EndModel 𝓘(ℝ,V4) (capSphereTimeMap x d) (p,0) (v,0) =
      sphereAmbientTangent p v := by
  let j : S3 → S3 × ℝ := fun q => (q,0)
  have hj : ContMDiff (𝓡 3) EndModel ∞ j := contMDiff_id.prodMk contMDiff_const
  have he : capSphereTimeMap x d ∘ j = (Subtype.val : S3 → V4) :=
    funext (actualOutgoingClock_zero x d)
  have hcons : mfderiv (𝓡 3) EndModel j p v = (v,0) := by
    change (mfderiv (𝓡 3) EndModel (fun q : S3 => (id q,(0 : ℝ))) p) v = _
    rw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const]
    simp [mfderiv_id,mfderiv_const]
    rfl
  have H : mvfderiv (𝓡 3) ((capSphereTimeMap x d) ∘ j) p v =
      mvfderiv EndModel (capSphereTimeMap x d) (j p) (mfderiv (𝓡 3) EndModel j p v) := by
    rw [mvfderiv_comp p (((capSphereTimeMap_contMDiff x d) (j p)).mdifferentiableAt (by simp))
      ((hj p).mdifferentiableAt (by simp))]
    rfl
  rw [he,hcons] at H
  exact H.symm

#print axioms actualOutgoingClock_radialComponent
#print axioms actualOutgoingClock_zero_spatialDerivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
