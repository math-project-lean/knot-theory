import KnotHolonomy.Geometry.SurfaceNativeDiskRecognition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

noncomputable section

universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ProperSliceRadialPairing

open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse
open SurfaceNativeDiskRecognition SurfaceOuterCollarField
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open Manifold
open scoped Manifold ContDiff InnerProductSpace

theorem proper_slice_normalized_collar_radial_pairing
    (S : CompactOrientedSurface.{u}) (K : Representative)
    (v : ProperSliceSurface S K) (z : Circle) :
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let p := S.boundary.map z
  let W := normalizedInwardField f bc p
  mvfderiv boundaryModel (fun q : S.core.carrier => ‖v.embedding q‖ ^ 2) p W =
    2 * ⟪v.embedding p,
      mvfderiv boundaryModel (fun q : S.core.carrier => v.embedding q) p W⟫_ℝ := by
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let p : S.core.carrier := S.boundary.map z
  let W : TangentSpace boundaryModel p := normalizedInwardField f bc p
  let V : S.core.carrier → E4 := fun q => v.embedding q
  let Q : E4 → ℝ := fun x => ‖x‖ ^ 2
  change mvfderiv boundaryModel (Q ∘ V) p W =
    2 * ⟪V p, mvfderiv boundaryModel V p W⟫_ℝ
  have hV : ContMDiff boundaryModel 𝓘(ℝ, E4) ∞ V :=
    v.embedding.contMDiff
  have hQ : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) ∞ Q :=
    contMDiff_iff_contDiff.mpr (contDiff_norm_sq ℝ)
  have hVm : MDifferentiableAt boundaryModel 𝓘(ℝ, E4) V p :=
    hV.mdifferentiableAt (by simp)
  have hQm : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) Q (V p) :=
    hQ.mdifferentiableAt (by simp)
  calc
    mvfderiv boundaryModel (Q ∘ V) p W =
        (mvfderiv 𝓘(ℝ, E4) Q (V p))
          ((mfderiv boundaryModel 𝓘(ℝ, E4) V p) W) :=
      mvfderiv_comp_apply p hQm hVm W
    _ = (fderiv ℝ Q (V p))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (V p))
          ((mfderiv boundaryModel 𝓘(ℝ, E4) V p) W)) := by
      simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe]
    _ = 2 * ⟪V p, mvfderiv boundaryModel V p W⟫_ℝ := by
      rw [show fderiv ℝ Q (V p) = 2 • innerSL ℝ (V p) from
        fderiv_norm_sq_apply (V p)]
      change (2 • innerSL ℝ (V p)) (mvfderiv boundaryModel V p W) =
        2 * ⟪V p, mvfderiv boundaryModel V p W⟫_ℝ
      simp only [two_smul, _root_.add_apply, innerSL_apply_apply, two_mul]

end KnotHolonomy.ProofExecution20261021.Task0304ProperSliceRadialPairing

end
