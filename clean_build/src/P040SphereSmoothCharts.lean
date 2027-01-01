import P040SphereChartCoordinates
import P040SphereSmoothOutward
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
open Set CategoryTheory Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere
open PD04 PD05 DG01 DG01.RationalCap
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap

attribute [local instance] sphereNorthNormedSpace

/-- The exact source-positive chart is smooth in the original Sphere2 manifold. -/
theorem spherePositiveChart_contMDiffOn (p : Sphere2) :
 ContMDiffOn (𝓡 2) (𝓡 2) ∞ (spherePositiveChart p) (spherePositiveChart p).source := by
 exact (spherePositiveCoordinates.contDiff.contMDiff.comp_contMDiffOn
   (nativeOutward_smooth (sphereChartIndex p))).mono (fun _ hp => hp.1)

/-- The original stereographic inverse is globally smooth on the ordered plane. -/
theorem spherePositiveChart_inverse_contMDiff (p : Sphere2) :
 ContMDiff (𝓡 2) (𝓡 2) ∞ (spherePositiveChart p).symm := by
 exact (nativeOutward_inverse_smooth (sphereChartIndex p)).comp
   spherePositiveCoordinates.symm.contDiff.contMDiff

theorem spherePositiveChart_inverse_contMDiffOn (p : Sphere2) :
 ContMDiffOn (𝓡 2) (𝓡 2) ∞ (spherePositiveChart p).symm (spherePositiveChart p).target :=
 (spherePositiveChart_inverse_contMDiff p).contMDiffOn


#print axioms spherePositiveChart_contMDiffOn
#print axioms spherePositiveChart_inverse_contMDiffOn
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere
