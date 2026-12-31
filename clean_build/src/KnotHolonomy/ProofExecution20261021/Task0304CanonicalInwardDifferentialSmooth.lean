import KnotHolonomy.Geometry.SurfaceOuterCollarField
import KnotHolonomy.Geometry.SurfaceNativeDiskRecognition
import KnotHolonomy.Dots.SharedGeometry
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

universe u
namespace KnotHolonomy.ProofExecution20261021.Task0304CanonicalInwardDifferentialSmooth
open Manifold
open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse
open SurfaceNativeDiskRecognition SurfaceOuterCollarField
open KnotHolonomy.Dots.SharedGeometry

theorem canonical_inward_mvfderiv_contMDiff
    (S : CompactOrientedSurface.{u})
    (F : S.core.carrier → E4)
    (hF : ContMDiff boundaryModel 𝓘(ℝ, E4) ∞ F) :
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  ContMDiff boundaryModel 𝓘(ℝ, E4) ∞
    (fun p : S.core.carrier =>
      mvfderiv boundaryModel F p (normalizedInwardField f bc p)) := by
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let sigma : S.core.carrier → TangentBundle boundaryModel S.core.carrier :=
    fun p => ⟨p, normalizedInwardField f bc p⟩
  have hW : ContMDiff boundaryModel boundaryModel.tangent ∞ sigma :=
    normalizedInwardField_contMDiff f bc
  have hTF : ContMDiff boundaryModel.tangent (𝓘(ℝ, E4)).tangent ∞
      (tangentMap boundaryModel 𝓘(ℝ, E4) F) :=
    hF.contMDiff_tangentMap (by simp)
  have hP : ContMDiff (𝓘(ℝ, E4)).tangent 𝓘(ℝ, E4) ∞
      (fun p : TangentBundle 𝓘(ℝ, E4) E4 => p.2) :=
    contMDiff_snd_tangentBundle_modelSpace E4 𝓘(ℝ, E4)
  have hC : ContMDiff boundaryModel 𝓘(ℝ, E4) ∞
      (fun p => (tangentMap boundaryModel 𝓘(ℝ, E4) F (sigma p)).2) :=
    hP.comp (hTF.comp hW)
  have hEq :
      (fun p => (tangentMap boundaryModel 𝓘(ℝ, E4) F (sigma p)).2) =
      (fun p => mvfderiv boundaryModel F p (normalizedInwardField f bc p)) := by
    funext p
    rfl
  rw [hEq] at hC
  exact hC

end KnotHolonomy.ProofExecution20261021.Task0304CanonicalInwardDifferentialSmooth
