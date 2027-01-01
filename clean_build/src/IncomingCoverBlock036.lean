import IncomingRotation036
import BlockIso036

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open KnotHolonomy.ContractRevision20261110 SourceActualIncomingBallNative001

namespace Knot036.Chart

open private incoming_embedding_entries incoming_kernel_back from IncomingRotation036
open private planeFirst_apply from AxialDet036
open private axis_iso_det from BlockIso036

theorem incoming_cone_chart :
    ∃ Q : Axis2 →L[ℝ] Axis2, (∀ z, ‖Q z‖ = ‖z‖) ∧ Q.det * Q.det = 1 ∧
      (∀ v : Plane, Complex.orthonormalBasisOneI.repr (incomingNormalCoordinate v) =
        Q (planeLast v)) ∧
      (∀ v : Plane, incomingPlaneProjection v = axisBase (planeFirst v)) ∧
      (∀ z : Axis2, incomingNormalEmbedding (Complex.orthonormalBasisOneI.repr.symm (Q z)) =
        axisNorm z) := by
  let e := Complex.orthonormalBasisOneI.repr
  let Q : Axis2 →L[ℝ] Axis2 :=
    e.toContinuousLinearEquiv.toContinuousLinearMap.comp (incomingNormalCoordinate.comp inclNorm)
  have hKernel (v : Plane) : incomingNormalCoordinate (incomingPlaneProjection v) = 0 := by
    have h := congrArg incomingNormalCoordinate (incomingPlane_normal_split v)
    rw [map_add, incomingNormalCoordinate_embedding] at h
    exact add_right_cancel (h.trans (zero_add (incomingNormalCoordinate v)).symm)
  have hEmbedFirst (w : ℂ) : planeFirst (incomingNormalEmbedding w) = 0 := by
    apply PiLp.ext
    intro j
    change planeFirst (incomingNormalEmbedding w) j = (0 : Axis2) j
    rw [planeFirst_apply, PiLp.zero_apply]
    fin_cases j
    · exact (incoming_embedding_entries w).1
    · exact (incoming_embedding_entries w).2.1
  have hPlane (v : Plane) : incomingPlaneProjection v = axisBase (planeFirst v) := by
    have hFirst : planeFirst (incomingPlaneProjection v) = planeFirst v := by
      have h := congrArg planeFirst (incomingPlane_normal_split v)
      rw [map_add, hEmbedFirst, add_zero] at h
      exact h
    have hLast : planeLast (incomingPlaneProjection v) = 0 := by
      obtain ⟨h₂, h₃⟩ := incoming_kernel_back (incomingPlaneProjection v) (hKernel v)
      apply PiLp.ext
      intro j
      change planeLast (incomingPlaneProjection v) j = (0 : Axis2) j
      rw [planeLast_apply, PiLp.zero_apply]
      fin_cases j
      · exact h₂
      · exact h₃
    have hZero : axisNorm (0 : Axis2) = 0 := map_zero inclNorm
    have h := (lastFirst_sum (incomingPlaneProjection v)).symm
    rw [hFirst, hLast, hZero, add_zero] at h
    exact h
  have hAxis (u : Axis2) : incomingNormalCoordinate (axisBase u) = 0 := by
    have hFix : incomingPlaneProjection (axisBase u) = axisBase u := by
      rw [hPlane, planeFirst_left]
    simpa only [hFix] using hKernel (axisBase u)
  have hCoord (v : Plane) : e (incomingNormalCoordinate v) = Q (planeLast v) := by
    have h := congrArg incomingNormalCoordinate (lastFirst_sum v)
    rw [map_add, hAxis, zero_add] at h
    exact congrArg e h.symm
  have hEmbed (z : Axis2) : incomingNormalEmbedding (e.symm (Q z)) = axisNorm z := by
    have hZero : axisBase (0 : Axis2) = 0 := map_zero inclAxis
    have h := incomingPlane_normal_split (axisNorm z)
    rw [hPlane, planeFirst_norm, hZero, zero_add] at h
    change incomingNormalEmbedding (e.symm (e (incomingNormalCoordinate (axisNorm z)))) = _
    rw [e.symm_apply_apply]
    exact h
  have hNorm (z : Axis2) : ‖Q z‖ = ‖z‖ := by
    calc
      _ = ‖e.symm (Q z)‖ := (e.symm.norm_map _).symm
      _ = ‖incomingNormalEmbedding (e.symm (Q z))‖ := (incomingNormalEmbedding.norm_map _).symm
      _ = ‖axisNorm z‖ := congrArg norm (hEmbed z)
      _ = _ := axisNorm_norm z
  exact ⟨Q, hNorm, axis_iso_det Q hNorm, hCoord, hPlane, hEmbed⟩

#print axioms incoming_cone_chart

end Knot036.Chart
