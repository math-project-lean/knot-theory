import ClosedCapSquare
import OrdinarySlots
import IncomingReadPair
import TwoOrientation036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Function Filter Manifold CategoryTheory
open scoped Topology ContDiff Manifold

namespace Knot036.Two

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306 PD06 GC11

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E2 Y]
variable [IsManifold 𝓘(ℝ,E2) ∞ Y] [T2Space Y]

theorem chart_ray_det (O O' : SmoothOrientation (n:=2) Y) (p : Y)
    (h : ∀ w, 0 < O.topForm p w ↔ 0 < O'.topForm p w) :
    0 < ((surfacePointCorrection O p).symm.trans
      (surfacePointCorrection O' p)).toLinearEquiv.toLinearMap.det := by
  let A := surfacePointCorrection O p
  let B := surfacePointCorrection O' p
  let T := A.symm.trans B
  let basis_area := O.topForm p (EuclideanSpace.basisFun (Fin 2) ℝ)
  have ha : 0 < basis_area * A.symm.toContinuousLinearMap.det := by
    change 0 < O.topForm p (EuclideanSpace.basisFun (Fin 2) ℝ) *
      A.symm.toContinuousLinearMap.det
    rw [← twoTopForm_linear_basis O p]
    exact surfacePointChart_inverse_positive O p
  have hb : 0 < basis_area * B.symm.toContinuousLinearMap.det := by
    change 0 < O.topForm p (EuclideanSpace.basisFun (Fin 2) ℝ) *
      B.symm.toContinuousLinearMap.det
    rw [← twoTopForm_linear_basis O p]
    exact (h _).mpr (surfacePointChart_inverse_positive O' p)
  have hcomp : B.symm.toContinuousLinearMap.comp T.toContinuousLinearMap =
      A.symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    exact B.symm_apply_apply (A.symm v)
  have hdet : (B.symm.toContinuousLinearMap.comp T.toContinuousLinearMap).det =
      B.symm.toContinuousLinearMap.det * T.toContinuousLinearMap.det :=
    LinearMap.det_comp B.symm.toContinuousLinearMap.toLinearMap
      T.toContinuousLinearMap.toLinearMap
  have hpos : 0 < (basis_area * B.symm.toContinuousLinearMap.det) * T.toContinuousLinearMap.det := by
    rw [mul_assoc, ← hdet, hcomp]
    exact ha
  exact pos_of_mul_pos_right hpos hb.le

theorem chart_ray_read (O O' : SmoothOrientation (n:=2) Y) (p q : Y) :
    surfacePointChart O' p q =
      ((surfacePointCorrection O p).symm.trans (surfacePointCorrection O' p))
        (surfacePointChart O p q) := by
  let A := surfacePointCorrection O p
  let B := surfacePointCorrection O' p
  change B (chartAt E2 p q) = B (A.symm (A (chartAt E2 p q)))
  exact congrArg B (A.symm_apply_apply (chartAt E2 p q)).symm

#print axioms chart_ray_det
#print axioms chart_ray_read

end Knot036.Two

end
