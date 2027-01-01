import SplittingColumns036
import P040NE02SignedCount
import SectionCoordinates036
import NormalCover036
import CenterDerivative036
import PostedDerivative
import OutgoingWindow
import TestRegion036
import SubtypeRoots036
import OutsideRule
import RetainedLift
import CapGapOutside
import SourceMatch
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import ClosedTargetFrame
import IncomingWeighted
import IncomingProjected
import OutgoingProjected
import OutgoingWeighted
import BothSlices
import AddedData
import CapTangentSquare
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
open Set Function Filter Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace Knot036.Two
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306 PD06 GC11
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E2 Y]
variable [IsManifold 𝓘(ℝ,E2) ∞ Y] [T2Space Y]

lemma plainTwoChart_inverse_derivative (p : Y) :
    HasMFDerivAt 𝓘(ℝ,E2) 𝓘(ℝ,E2) (chartAt E2 p).symm
      (chartAt E2 p p) (ContinuousLinearMap.id ℝ E2) := by
  have h := (mdifferentiableWithinAt_extChartAt_symm (I:=𝓘(ℝ,E2))
    ((extChartAt 𝓘(ℝ,E2) p).map_source (mem_extChartAt_source p))).hasMFDerivWithinAt
  rw [mfderivWithin_range_extChartAt_symm] at h
  have hh := h.hasMFDerivAt (by simp)
  simpa [extChartAt,OpenPartialHomeomorph.extend,ModelWithCorners.toPartialEquiv] using! hh

theorem surfacePointChart_inverse_derivative (O : SmoothOrientation (n:=2) Y) (p : Y) :
    HasMFDerivAt 𝓘(ℝ,E2) 𝓘(ℝ,E2) (surfacePointChart O p).symm
      (surfacePointChart O p p) (surfacePointCorrection O p).symm.toContinuousLinearMap := by
  let R := surfacePointCorrection O p
  have he : R.symm (surfacePointChart O p p) = chartAt E2 p p := R.symm_apply_apply _
  have hc : HasMFDerivAt 𝓘(ℝ,E2) 𝓘(ℝ,E2) (chartAt E2 p).symm
      (R.symm (surfacePointChart O p p)) (ContinuousLinearMap.id ℝ E2) := by
    rw [he]
    exact plainTwoChart_inverse_derivative p
  have hr : HasMFDerivAt 𝓘(ℝ,E2) 𝓘(ℝ,E2) R.symm
      (surfacePointChart O p p) R.symm.toContinuousLinearMap := R.symm.hasFDerivAt.hasMFDerivAt
  simpa only [ContinuousLinearMap.id_comp] using! hc.comp (surfacePointChart O p p) hr

lemma twoTopForm_linear_basis (O : SmoothOrientation (n:=2) Y) (p : Y) (L : E2 →L[ℝ] E2) :
    O.topForm p (fun i => L (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      O.topForm p (EuclideanSpace.basisFun (Fin 2) ℝ) * L.det := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let A : E2 [⋀^Fin 2]→ₗ[ℝ] ℝ := (show E2 [⋀^Fin 2]→L[ℝ] ℝ from O.topForm p).toAlternatingMap
  change A (L.toLinearMap ∘ b) = A b * LinearMap.det L.toLinearMap
  calc
    A (L.toLinearMap ∘ b) = (A b • b.det) (L.toLinearMap ∘ b) :=
      congrArg (fun a : E2 [⋀^Fin 2]→ₗ[ℝ] ℝ => a (L.toLinearMap ∘ b)) (A.eq_smul_basis_det b)
    _ = A b * LinearMap.det L.toLinearMap := by
      simp only [AlternatingMap.smul_apply,smul_eq_mul,Module.Basis.det_comp,Module.Basis.det_self,mul_one]

theorem surface_chart_center (O : SmoothOrientation (n:=2) Y) (p : Y) :
    physicalSurfaceChartCoefficient O p p = O.topForm p (EuclideanSpace.basisFun (Fin 2) ℝ) := by
  let e := extChartAt 𝓘(ℝ,E2) p
  have h : e.symm (e p) = p := e.left_inv (mem_extChartAt_source p)
  have hd : (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) e.symm (e p)) =
      ContinuousLinearMap.id ℝ E2 := by
    k036_done (plainTwoChart_inverse_derivative p).mfderiv
  let L (z : Y) := (show E2 [⋀^Fin 2]→L[ℝ] ℝ from O.topForm z)
  have hb : (show Fin 2 → E2 from chartFrame (n:=2) p (e p)) =
      ⇑(EuclideanSpace.basisFun (Fin 2) ℝ) := by
    funext i
    k036_done DFunLike.congr_fun hd ((EuclideanSpace.basisFun (Fin 2) ℝ) i)
  change L (e.symm (e p)) (show Fin 2 → E2 from chartFrame (n:=2) p (e p)) = _
  rw [hb,h]
  rfl

theorem surfacePointChart_inverse_positive (O : SmoothOrientation (n:=2) Y) (p : Y) :
    0 < O.topForm p (fun i => (surfacePointCorrection O p).symm
      (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  let R := surfacePointCorrection O p
  have cal := surfacePointCorrection_pos O p
  have coeff := surface_chart_center O p
  have hi : R.symm.toContinuousLinearMap.comp R.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ E2 := by
    apply ContinuousLinearMap.ext
    intro v
    exact R.symm_apply_apply v
  have det : R.symm.toContinuousLinearMap.det * R.toContinuousLinearMap.det = 1 := by
    have h := congrArg ContinuousLinearMap.det hi
    change LinearMap.det (R.symm.toLinearEquiv.toLinearMap.comp R.toLinearEquiv.toLinearMap) = _ at h
    change LinearMap.det (R.symm.toLinearEquiv.toLinearMap.comp R.toLinearEquiv.toLinearMap) =
      LinearMap.det (LinearMap.id : E2 →ₗ[ℝ] E2) at h
    rw [LinearMap.det_comp,LinearMap.det_id] at h
    exact h
  have ne : R.symm.toContinuousLinearMap.det ≠ 0 := by
    intro h
    rw [h,zero_mul] at det
    exact zero_ne_one det
  have pos := mul_pos cal (sq_pos_of_ne_zero ne)
  have hframe := twoTopForm_linear_basis O p R.symm.toContinuousLinearMap
  have algebra : (R.toContinuousLinearMap.det * physicalSurfaceChartCoefficient O p p) *
      R.symm.toContinuousLinearMap.det ^ 2 =
      physicalSurfaceChartCoefficient O p p * R.symm.toContinuousLinearMap.det := by
    linear_combination (physicalSurfaceChartCoefficient O p p * R.symm.toContinuousLinearMap.det) * det
  have eq := algebra.trans
    (congrArg (fun a : ℝ => a * R.symm.toContinuousLinearMap.det) coeff)
  exact lt_of_lt_of_eq (eq ▸ pos) hframe.symm

#print axioms plainTwoChart_inverse_derivative
#print axioms twoTopForm_linear_basis
#print axioms surface_chart_center
#print axioms surfacePointChart_inverse_derivative
#print axioms surfacePointChart_inverse_positive
end Knot036.Two

end
