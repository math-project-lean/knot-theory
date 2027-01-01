import RetainedCone036
import BlockSign036
import IncomingCoverBlock036
import ConeAxes036

noncomputable section
set_option autoImplicit false

open KnotHolonomy.ContractRevision20261110
  SourceActualIncomingBallNative001 SourceNativeComplexCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

namespace Knot036.Chart

theorem incoming_cone_pos (n : ℕ) (T : Frame4)
    (hT : ∀ v, incomingNativeCover n v = T (coneModel n v))
    (hA : ∀ u, T (axisBase u) = axisBase u) (hn : 0 < n) :
    0 < T.toLinearMap.det := by
  obtain ⟨Q, hQ, hDet, hCoord, hPlane, _⟩ := incoming_cone_chart
  let M : TangentMat := T.toContinuousLinearMap
  let e := Complex.orthonormalBasisOneI.repr
  have hZero : axisBase (0 : Axis2) = 0 := map_zero inclAxis
  have hFirst : firstBlock M = ContinuousLinearMap.id ℝ Axis2 := by
    apply ContinuousLinearMap.ext
    intro u
    change planeFirst (T (axisBase u)) = u
    rw [hA u, planeFirst_left]
  have hAxis (u : Axis2) : M (axisBase u) = axisBase (firstBlock M u) := by
    rw [hFirst]
    exact hA u
  have hNormal : Q.comp (lastBlock M) = turnPower n Q := by
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := coverMap_surjective (n := n) hn.ne' z
    have hNative :
        incomingNativeCover n (axisNorm w) =
          incomingNormalEmbedding (e.symm (coverMap n (Q w))) := by
      change incomingPlaneProjection (axisNorm w) +
        incomingNormalEmbedding
          (e.symm (coverMap n (e (incomingNormalCoordinate (axisNorm w))))) = _
      rw [hPlane, planeFirst_norm, hZero, zero_add, hCoord, planeLast_right]
    have hCone : coneModel n (axisNorm w) = axisNorm (coverMap n w) := by
      rw [coneModel, planeFirst_norm, hZero, zero_add, planeLast_right]
    have hRead :
        incomingNormalEmbedding (e.symm (coverMap n (Q w))) =
          T (axisNorm (coverMap n w)) :=
      hNative.symm.trans ((hT (axisNorm w)).trans (congrArg T hCone))
    calc
      (Q.comp (lastBlock M)) (coverMap n w) =
          Q (planeLast (T (axisNorm (coverMap n w)))) := rfl
      _ = Q (planeLast (incomingNormalEmbedding (e.symm (coverMap n (Q w))))) :=
        congrArg (fun v : Plane => Q (planeLast v)) hRead.symm
      _ = e (incomingNormalCoordinate (incomingNormalEmbedding (e.symm (coverMap n (Q w))))) :=
        (hCoord _).symm
      _ = coverMap n (Q w) := by
        rw [incomingNormalCoordinate_embedding, e.apply_symm_apply]
      _ = turnPower n Q (coverMap n w) := cone_orthogonal n Q hQ hDet w
  have hUnit : ‖Q (axialBasis 0)‖ = 1 :=
    (hQ (axialBasis 0)).trans ((EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 0)
  have hProduct : Q.det * (lastBlock M).det = Q.det := by
    calc
      _ = (Q.comp (lastBlock M)).det :=
        (LinearMap.det_comp Q.toLinearMap (lastBlock M).toLinearMap).symm
      _ = (turnPower n Q).det := congrArg (fun L : Axis2 →L[ℝ] Axis2 => L.det) hNormal
      _ = _ := turnPower_det n Q hUnit
  have hLast : (lastBlock M).det = 1 := by
    calc
      _ = (Q.det * Q.det) * (lastBlock M).det := by rw [hDet, one_mul]
      _ = Q.det * (Q.det * (lastBlock M).det) := mul_assoc _ _ _
      _ = 1 := by rw [hProduct, hDet]
  change 0 < M.det
  rw [blocks_det M hAxis, hFirst, hLast]
  change 0 < (LinearMap.id : Axis2 →ₗ[ℝ] Axis2).det * 1
  rw [LinearMap.det_id]
  norm_num

#print axioms incoming_cone_pos

end Knot036.Chart
