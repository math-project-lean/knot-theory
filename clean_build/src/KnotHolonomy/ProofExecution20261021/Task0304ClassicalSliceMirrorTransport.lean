import KnotHolonomy.Family.TwoTermRationalNumerator
import KnotHolonomy.Handoff20261011.ClassicalGenusComparison
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import Mathlib.Geometry.Manifold.Diffeomorph

noncomputable section
universe u

open scoped Manifold ContDiff

namespace KnotHolonomy.ProofExecution20261021.Task0304ClassicalSliceMirrorTransport

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Geometry
open SurfaceLocalGeometry SurfaceGenus
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.TwoTermRationalNumerator

/-- The canonical sphere reflection, with the original circle label. -/
def mirroredRepresentative (K : Representative) : Representative :=
  K.transDiffeomorph spherePlaneMirror

private theorem mirroredRepresentative_ambientKnot (K : Representative) (z : Circle) :
    ambientKnot (mirroredRepresentative K) z = ambientPlaneMirror (ambientKnot K z) := by
  rfl

/-- Reflect an arbitrary original proper slice surface on the same carrier. -/
def classicalProperSliceSurface_mirror
    {S : CompactOrientedSurface.{u}} {K : Representative}
    (w : ClassicalProperSliceSurface S K) :
    ClassicalProperSliceSurface S (mirroredRepresentative K) where
  map := fun p => ambientPlaneMirror (w.map p)
  smoothEmbedding := by
    let e4Mirror := ambientPlaneMirror.toContinuousLinearEquiv.toDiffeomorph
    exact TauCeti.isSmoothEmbedding_diffeomorph_comp w.smoothEmbedding e4Mirror
  boundary_eq := by
    intro z
    calc
      ambientPlaneMirror (w.map (S.boundary.map z)) =
          ambientPlaneMirror (ambientKnot K z) := congrArg ambientPlaneMirror (w.boundary_eq z)
      _ = ambientKnot (mirroredRepresentative K) z :=
        (mirroredRepresentative_ambientKnot K z).symm
  closedBall := by
    intro p
    calc
      ‖ambientPlaneMirror (w.map p)‖ = ‖w.map p‖ :=
        ambientPlaneMirror.norm_map (w.map p)
      _ ≤ 1 := w.closedBall p
  spherePreimage := by
    calc
      {p : S.core.carrier | ‖ambientPlaneMirror (w.map p)‖ = 1} =
          {p : S.core.carrier | ‖w.map p‖ = 1} := by
        ext p
        change ‖ambientPlaneMirror (w.map p)‖ = 1 ↔ ‖w.map p‖ = 1
        rw [ambientPlaneMirror.norm_map]
      _ = boundaryModel.boundary S.core.carrier := w.spherePreimage

end KnotHolonomy.ProofExecution20261021.Task0304ClassicalSliceMirrorTransport
