import KnotHolonomy.Geometry.SurfaceNativeDiskRecognition

/-!
# Disjoint ambient images of the original retained surface pieces

The original Seifert embedding remains on the unit sphere. A positive cutoff
for the original relative function excludes the intrinsic boundary of the
original proper slice surface, so that retained image lies strictly inside
the ball. This helper separates only these two original retained pieces.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
universe u v

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalRetainedSurfaceImagesDisjoint

open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceRelativeMorse
open SurfaceNativeDiskRecognition
open KnotHolonomy.Unknotting.KnotType

/-- The same original retained Seifert and proper slice pieces have disjoint images. -/
theorem original_retained_surface_images_disjoint
    (SF : CompactOrientedSurface.{u}) (SS : CompactOrientedSurface.{v})
    (KF KS : Representative) (FF : SeifertSurface SF KF) (v : ProperSliceSurface SS KS)
    (aF aS : ℝ) (_haF : 0 < aF) (haS : 0 < aS) :
  let fF := initialRelativeFunction (S := SF.core.carrier)
  let fS := initialRelativeFunction (S := SS.core.carrier)
  Disjoint
    ((fun pF : SF.core.carrier =>
        (FF.embedding pF : KnotHolonomy.Dots.SharedGeometry.E4)) ''
      {pF : SF.core.carrier | fF pF ≤ 1 - aF})
    ((v.embedding : SS.core.carrier → KnotHolonomy.Dots.SharedGeometry.E4) ''
      {pS : SS.core.carrier | fS pS ≤ 1 - aS}) := by
  let fF := initialRelativeFunction (S := SF.core.carrier)
  let fS := initialRelativeFunction (S := SS.core.carrier)
  change Disjoint
    ((fun pF : SF.core.carrier =>
        (FF.embedding pF : KnotHolonomy.Dots.SharedGeometry.E4)) ''
      {pF : SF.core.carrier | fF pF ≤ 1 - aF})
    ((v.embedding : SS.core.carrier → KnotHolonomy.Dots.SharedGeometry.E4) ''
      {pS : SS.core.carrier | fS pS ≤ 1 - aS})
  let bcS := core_boundary_conditions SS.core
  refine Set.disjoint_left.mpr ?_
  intro x hxF hxS
  obtain ⟨pF, _hpF, rfl⟩ := hxF
  obtain ⟨pS, hpS, hEq⟩ := hxS
  have hnotBoundary : ¬ boundaryModel.IsBoundaryPoint pS := by
    intro hb
    have hf : fS pS = 1 := bcS.1 pS hb
    change fS pS ≤ 1 - aS at hpS
    rw [hf] at hpS
    linarith
  have hInterior :=
    (boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint pS).mpr hnotBoundary
  have hSliceNormLt := v.interior_mem pS hInterior
  have hSphereNorm : ‖(FF.embedding pF : KnotHolonomy.Dots.SharedGeometry.E4)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (FF.embedding pF).property
  rw [hEq] at hSliceNormLt
  exact (ne_of_lt hSliceNormLt) hSphereNorm

end KnotHolonomy.ProofExecution20261021.Task0304OriginalRetainedSurfaceImagesDisjoint
