import RetainedCone036
import IncomingCoverBlock036
import ConeAxes036

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open KnotHolonomy.ContractRevision20261110
  SourceActualIncomingBallNative001 SourceNativeComplexCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

namespace Knot036.Chart

private def incoming_injective_equiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [CompleteSpace X] (L : X →L[ℝ] X)
    (hinj : Function.Injective L) : X ≃L[ℝ] X :=
  ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hinj))

private def incoming_norm_equiv (L : Axis2 →L[ℝ] Axis2)
    (hn : ∀ z, ‖L z‖ = ‖z‖) : Axis2 ≃L[ℝ] Axis2 :=
  let J : Axis2 →ₗᵢ[ℝ] Axis2 := ⟨L.toLinearMap, hn⟩
  incoming_injective_equiv L J.injective

theorem incoming_cone_reduction (n : ℕ) :
    ∃ T : Frame4, (∀ v : Plane, incomingNativeCover n v = T (coneModel n v)) ∧
      (∀ u : Axis2, T (axisBase u) = axisBase u) := by
  obtain ⟨Q, hQ, hDet, hCoord, hPlane, hEmbed⟩ := incoming_cone_chart
  have hUnit : ‖Q (axialBasis 0)‖ = 1 :=
    (hQ (axialBasis 0)).trans ((EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 0)
  let U := incoming_norm_equiv Q hQ
  let W := incoming_norm_equiv (turnPower n Q) (turnPower_norm n Q hUnit hDet)
  let V := W.trans U.symm
  have hV (z : Axis2) : Q (V z) = turnPower n Q z :=
    U.apply_symm_apply (turnPower n Q z)
  let R : Plane →L[ℝ] Plane :=
    inclAxis.comp planeFirst + inclNorm.comp (V.toContinuousLinearMap.comp planeLast)
  have hR (v : Plane) : R v = axisBase (planeFirst v) + axisNorm (V (planeLast v)) := rfl
  have hFirst (v : Plane) : planeFirst (R v) = planeFirst v := by
    rw [hR, map_add, planeFirst_left, planeFirst_norm, add_zero]
  have hLast (v : Plane) : planeLast (R v) = V (planeLast v) := by
    rw [hR, map_add, planeLast_base, planeLast_right, zero_add]
  have hInjective : Function.Injective R := by
    intro v w h
    have hF := congrArg planeFirst h
    have hL := congrArg planeLast h
    rw [hFirst v, hFirst w] at hF
    rw [hLast v, hLast w] at hL
    have hN := V.injective hL
    calc
      _ = axisBase (planeFirst v) + axisNorm (planeLast v) := (lastFirst_sum v).symm
      _ = axisBase (planeFirst w) + axisNorm (planeLast w) := by rw [hF, hN]
      _ = _ := lastFirst_sum w
  let T : Frame4 := incoming_injective_equiv R hInjective
  have hBlock (u z : Axis2) : T (axisBase u + axisNorm z) = axisBase u + axisNorm (V z) := by
    change R (axisBase u + axisNorm z) = _
    rw [hR, map_add, map_add, planeFirst_left, planeFirst_norm, add_zero,
      planeLast_base, planeLast_right, zero_add]
  refine ⟨T, ?_, ?_⟩
  · intro v
    let e := Complex.orthonormalBasisOneI.repr
    have hNormal :
        incomingNormalEmbedding (nativeComplexCover n (incomingNormalCoordinate v)) =
          axisNorm (V (coverMap n (planeLast v))) := by
      change incomingNormalEmbedding
        (e.symm (coverMap n (e (incomingNormalCoordinate v)))) = _
      rw [hCoord v, cone_orthogonal n Q hQ hDet (planeLast v),
        ← hV (coverMap n (planeLast v)), hEmbed]
    change incomingPlaneProjection v + incomingNormalEmbedding
      (nativeComplexCover n (incomingNormalCoordinate v)) = T (coneModel n v)
    rw [hPlane v, hNormal, coneModel, hBlock]
  · intro u
    have hZero : axisNorm (0 : Axis2) = 0 := map_zero inclNorm
    change R (axisBase u) = axisBase u
    rw [hR, planeFirst_left, planeLast_base, map_zero, hZero, add_zero]

#print axioms incoming_cone_reduction

end Knot036.Chart
