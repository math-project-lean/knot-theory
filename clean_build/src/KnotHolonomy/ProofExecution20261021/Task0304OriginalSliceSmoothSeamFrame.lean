import KnotHolonomy.ProofExecution20261021.Task0304OriginalSlicePointwiseSeamBasis
import KnotHolonomy.ProofExecution20261021.Task0304PhysicalBoundaryNormalTangentSmooth
import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceInwardColumnsSmooth
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

universe u
namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceSmoothSeamFrame

open Manifold
open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse
open SurfaceNativeDiskRecognition SurfaceOuterCollarField
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Dots.SharedGeometry
open Task0304PhysicalCompactSeifertBundle
open Task0304OriginalSlicePointwiseSeamBasis
open Task0304PhysicalBoundaryNormalTangentSmooth
open Task0304OriginalSliceInwardColumnsSmooth

theorem original_slice_smooth_seam_frame
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m)) :
  let SF := physicalPositiveSurface m hm
  let FF := physicalPositiveSeifertSurface m hm
  let fF := initialRelativeFunction (S := SF.core.carrier)
  let bcF := core_boundary_conditions SF.core
  let fS := initialRelativeFunction (S := w.surface.core.carrier)
  let bcS := core_boundary_conditions w.surface.core
  ∃ (Kprime : Representative) (v : ProperSliceSurface w.surface Kprime)
    (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle),
    (∀ z : Circle, v.embedding (w.surface.boundary.map (e z)) =
      (OrientedSphereChart.embedding (finalBoundary m hm z) : E4)) ∧
    ∃ B : Circle → Module.Basis (Fin 4) ℝ E4,
      (∀ z : Circle,
        let pF := SF.boundary.map z
        let pS := w.surface.boundary.map (e z)
        let WF := normalizedInwardField fF bcF pF
        let WS := normalizedInwardField fS bcS pS
        let N := fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z)
          (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
        let T := deriv (fun r : ℝ =>
          OrientedSphereChart.ambientMap (finalBoundary m hm (z * Circle.exp r))) 0
        let AF := mvfderiv boundaryModel
          (fun p : SF.core.carrier => (FF.embedding p : E4)) pF WF
        let AS := mvfderiv boundaryModel
          (fun p : w.surface.core.carrier => v.embedding p) pS WS
        (B z : Fin 4 → E4) = ![N, T, AF, AS]) ∧
      ∀ i : Fin 4,
        ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ (fun z : Circle => B z i) := by
  classical
  let SF := physicalPositiveSurface m hm
  let FF := physicalPositiveSeifertSurface m hm
  let fF := initialRelativeFunction (S := SF.core.carrier)
  let bcF := core_boundary_conditions SF.core
  let fS := initialRelativeFunction (S := w.surface.core.carrier)
  let bcS := core_boundary_conditions w.surface.core
  obtain ⟨Kprime, v, e, hboundary, hpoint⟩ :=
    original_slice_pointwise_seam_basis m hm h2 w
  let N : Circle → E4 := fun z =>
    fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z)
      (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
  let T : Circle → E4 := fun z =>
    deriv (fun r : ℝ =>
      OrientedSphereChart.ambientMap (finalBoundary m hm (z * Circle.exp r))) 0
  let AF : Circle → E4 := fun z =>
    let pF := SF.boundary.map z
    let WF := normalizedInwardField fF bcF pF
    mvfderiv boundaryModel
      (fun p : SF.core.carrier => (FF.embedding p : E4)) pF WF
  let AS : Circle → E4 := fun z =>
    let pS := w.surface.boundary.map (e z)
    let WS := normalizedInwardField fS bcS pS
    mvfderiv boundaryModel
      (fun p : w.surface.core.carrier => v.embedding p) pS WS
  let B : Circle → Module.Basis (Fin 4) ℝ E4 := fun z =>
    Classical.choose (hpoint z)
  have hcols (z : Circle) :
      (B z : Fin 4 → E4) = ![N z, T z, AF z, AS z] :=
    Classical.choose_spec (hpoint z)
  have hNT : ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ N ∧
      ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ T :=
    physical_boundary_normal_tangent_contMDiff m hm
  have hAFAS : ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ AF ∧
      ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ AS :=
    original_slice_inward_columns_contMDiff m hm w.surface Kprime v e
  have h0 : (fun z : Circle => B z (0 : Fin 4)) = N := by
    funext z
    simpa only [Matrix.cons_val_zero] using congrFun (hcols z) (0 : Fin 4)
  have h1 : (fun z : Circle => B z (1 : Fin 4)) = T := by
    funext z
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using
      congrFun (hcols z) (1 : Fin 4)
  have h2col : (fun z : Circle => B z (2 : Fin 4)) = AF := by
    funext z
    simpa only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
      congrFun (hcols z) (2 : Fin 4)
  have h3 : (fun z : Circle => B z (3 : Fin 4)) = AS := by
    funext z
    simpa only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] using
      congrFun (hcols z) (3 : Fin 4)
  refine ⟨Kprime, v, e, hboundary, B, ?_, ?_⟩
  · intro z
    exact hcols z
  · intro i
    fin_cases i
    · change ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ (fun z : Circle => B z (0 : Fin 4))
      rw [h0]
      exact hNT.1
    · change ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ (fun z : Circle => B z (1 : Fin 4))
      rw [h1]
      exact hNT.2
    · change ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ (fun z : Circle => B z (2 : Fin 4))
      rw [h2col]
      exact hAFAS.1
    · change ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ (fun z : Circle => B z (3 : Fin 4))
      rw [h3]
      exact hAFAS.2

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceSmoothSeamFrame
