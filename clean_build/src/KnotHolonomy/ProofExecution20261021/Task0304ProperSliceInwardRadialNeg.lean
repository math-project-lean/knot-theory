import KnotHolonomy.ProofExecution20261021.Task0304ProperSliceStrictRadialCollar
import KnotHolonomy.ProofExecution20261021.Task0304ProperSliceRadialPairing

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

noncomputable section
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ProperSliceInwardRadialNeg

open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse
open SurfaceNativeDiskRecognition SurfaceOuterCollarField
open KnotHolonomy.Unknotting.KnotType
open Manifold
open scoped Manifold ContDiff InnerProductSpace

private theorem scalar_neg_of_eq_twice {a b : ℝ}
    (ha : a < 0) (he : a = 2 * b) : b < 0 := by
  linarith only [ha, he]

theorem proper_slice_normalized_collar_inner_neg
    (S : CompactOrientedSurface.{u}) (K : Representative)
    (v : ProperSliceSurface S K) (z : Circle) :
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let p := S.boundary.map z
  let W := normalizedInwardField f bc p
  ⟪v.embedding p,
    mvfderiv boundaryModel (fun q : S.core.carrier => v.embedding q) p W⟫_ℝ < 0 := by
  exact scalar_neg_of_eq_twice
    (Task0304ProperSliceStrictRadialCollar.proper_slice_normalized_collar_radial_neg S K v z)
    (Task0304ProperSliceRadialPairing.proper_slice_normalized_collar_radial_pairing S K v z)

end KnotHolonomy.ProofExecution20261021.Task0304ProperSliceInwardRadialNeg

end
