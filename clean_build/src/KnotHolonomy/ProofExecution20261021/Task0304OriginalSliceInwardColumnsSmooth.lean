import KnotHolonomy.ProofExecution20261021.Task0304CanonicalInwardDifferentialSmooth
import KnotHolonomy.ProofExecution20261021.Task0304PhysicalCompactSeifertBundle
import KnotHolonomy.Geometry.SurfaceNativeDiskRecognition
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.KnotTheory.SmoothCircle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

universe u
namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceInwardColumnsSmooth
open Manifold
open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse
open SurfaceNativeDiskRecognition SurfaceOuterCollarField
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open Task0304PhysicalCompactSeifertBundle
open Task0304CanonicalInwardDifferentialSmooth

theorem original_slice_inward_columns_contMDiff
    (m : ℕ) (hm : 0 < m) (S : CompactOrientedSurface.{u})
    (Kprime : Representative) (v : ProperSliceSurface S Kprime)
    (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) :
  let SF := physicalPositiveSurface m hm
  let FF := physicalPositiveSeifertSurface m hm
  let fF := initialRelativeFunction (S := SF.core.carrier)
  let bcF := core_boundary_conditions SF.core
  let fS := initialRelativeFunction (S := S.core.carrier)
  let bcS := core_boundary_conditions S.core
  let AF : Circle → KnotHolonomy.Dots.SharedGeometry.E4 := fun z =>
    let pF := SF.boundary.map z
    let WF := normalizedInwardField fF bcF pF
    mvfderiv boundaryModel
      (fun p : SF.core.carrier => (FF.embedding p : KnotHolonomy.Dots.SharedGeometry.E4))
      pF WF
  let AS : Circle → KnotHolonomy.Dots.SharedGeometry.E4 := fun z =>
    let pS := S.boundary.map (e z)
    let WS := normalizedInwardField fS bcS pS
    mvfderiv boundaryModel
      (fun p : S.core.carrier => v.embedding p) pS WS
  ContMDiff (𝓡 1) 𝓘(ℝ, KnotHolonomy.Dots.SharedGeometry.E4) ∞ AF ∧
  ContMDiff (𝓡 1) 𝓘(ℝ, KnotHolonomy.Dots.SharedGeometry.E4) ∞ AS := by
  let SF := physicalPositiveSurface m hm
  let FF := physicalPositiveSeifertSurface m hm
  let _ : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hIncl : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞
      (fun p : Metric.sphere (0 : E4) 1 => (p : E4)) :=
    contMDiff_coe_sphere
  have hFF : ContMDiff boundaryModel 𝓘(ℝ, E4) ∞
      (fun p : SF.core.carrier => (FF.embedding p : E4)) :=
    hIncl.comp FF.embedding.contMDiff
  have hAF := (canonical_inward_mvfderiv_contMDiff SF
    (fun p : SF.core.carrier => (FF.embedding p : E4)) hFF).comp
      SF.boundary.map.contMDiff
  have hAS := (canonical_inward_mvfderiv_contMDiff S
    (fun p : S.core.carrier => v.embedding p) v.embedding.contMDiff).comp
      (S.boundary.map.contMDiff.comp e.contMDiff)
  exact ⟨hAF, hAS⟩

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceInwardColumnsSmooth
