import P015IncomingNativeMetricTransport
import GG39bActualCoarseBoundary


/-! Recovery reconstruction from the strict PASS source in this conversation.
Recheck the source hash and compile before adopting recovered bytes. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053NativeTubeScalar
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingRootTube001 SourceActualIncomingRootBallParameter001
open SourceActualIncomingFrameRoot001 SourceActualIncomingBallNative001
open SourceNativeComplexCover
open Geometry.GG41 Geometry.GG41Original

variable (n : ℕ) (hn : 0 < n)

theorem incoming_root_projection_readback (c : Circle) (z : incomingRootTubeDomain c) :
    incomingNativeSphereMap n (incomingRootBoundaryMap n hn c z) =
      tubeMap unknotRepresentative (z.val.1,coverMap n z.val.2) := by
  apply Subtype.ext
  change incomingNativeCover n (incomingRootBoundaryMap n hn c z).val = _
  have hv := incomingRootSphereDiffeomorph_value n hn c z
  change (incomingRootBoundaryMap n hn c z).val = _ at hv
  rw [hv]
  have hs := (incomingRootTubeDomain_iff c z.val).mp z.property
  have hc := incomingRootSphereVector_cover n hn c z.val.1 hs.2
    (Complex.orthonormalBasisOneI.repr.symm z.val.2)
  change incomingNativeCover n _ = ambientTube unknotRepresentative
    (z.val.1,Complex.orthonormalBasisOneI.repr
      (Complex.orthonormalBasisOneI.repr.symm
        (coverMap n (Complex.orthonormalBasisOneI.repr
          (Complex.orthonormalBasisOneI.repr.symm z.val.2))))) at hc
  simpa only [LinearIsometryEquiv.apply_symm_apply,
    KnotHolonomy.Family.KnotTubeMap.tubeMap_coe] using hc

include hn in
theorem incoming_native_tube_smoothAt_axis (f : UnitS3 → ℝ)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (fun y : UnitS3 => f (incomingNativeSphereMap n y)))
    (c : Circle) :
    ContMDiffAt sourceModel 𝓘(ℝ,ℝ) ∞
      (fun z : Source => f (tubeMap unknotRepresentative (z.1,coverMap n z.2))) (c,0) := by
  have hz : (c,(0 : E2)) ∈ incomingRootTubeDomain c := by
    apply (incomingRootTubeDomain_iff c _).mpr
    exact ⟨by simpa only [norm_zero] using tubeRadius_pos unknotRepresentative,
      incomingCircleRootDomain_center c⟩
  have hsub : ContMDiff sourceModel 𝓘(ℝ,ℝ) ∞
      (fun z : incomingRootTubeDomain c =>
        f (tubeMap unknotRepresentative (z.val.1,coverMap n z.val.2))) := by
    have h := hf.comp (incomingRootBoundaryMap_smooth n hn c)
    have he : (fun z : incomingRootTubeDomain c =>
        f (incomingNativeSphereMap n (incomingRootBoundaryMap n hn c z))) =
      (fun z : incomingRootTubeDomain c =>
        f (tubeMap unknotRepresentative (z.val.1,coverMap n z.val.2))) :=
      funext (fun z => congrArg f (incoming_root_projection_readback n hn c z))
    exact he ▸ h
  exact (contMDiffAt_subtype_iff (f := fun z : Source =>
    f (tubeMap unknotRepresentative (z.1,coverMap n z.2)))).mp (hsub ⟨(c,0),hz⟩)

theorem incoming_coarse_scalar_native_axis (i : IncomingChartIndex) (c : Circle) :
    ContMDiffAt sourceModel 𝓘(ℝ,ℝ) ∞
      (fun z : Source => (GG39bCoarseBoundary.incoming n hn).scalar i
        (tubeMap unknotRepresentative (z.1,coverMap n z.2))) (c,0) := by
  apply incoming_native_tube_smoothAt_axis n hn _ ?_ c
  have he : (fun y : IncomingBoundary =>
      (GG39bCoarseBoundary.incoming n hn).scalar i (incomingNativeSphereMap n y)) =
      (GG39bInvariantBoundary.incomingCover n hn).scalar i :=
    funext (GG39bCoarseBoundary.incoming_scalar_readback n hn i)
  rw [he]
  exact (GG39bInvariantBoundary.incomingCover n hn).smooth i

theorem incoming_coarse_guard_native_axis (i : IncomingChartIndex) (c : Circle) :
    ContMDiffAt sourceModel 𝓘(ℝ,ℝ) ∞
      (fun z : Source => (GG39bCoarseBoundary.incoming n hn).guard i
        (tubeMap unknotRepresentative (z.1,coverMap n z.2))) (c,0) := by
  apply incoming_native_tube_smoothAt_axis n hn _ ?_ c
  have he : (fun y : IncomingBoundary =>
      (GG39bCoarseBoundary.incoming n hn).guard i (incomingNativeSphereMap n y)) =
      (GG39bInvariantBoundary.incomingCover n hn).guard i :=
    funext (GG39bCoarseBoundary.incoming_guard_readback n hn i)
  rw [he]
  exact (GG39bInvariantBoundary.incomingCover n hn).guard_smooth i

#print axioms incoming_coarse_scalar_native_axis
#print axioms incoming_coarse_guard_native_axis
#print axioms incoming_root_projection_readback
#print axioms incoming_native_tube_smoothAt_axis
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053NativeTubeScalar
