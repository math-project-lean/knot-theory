import GaugeAxes036
import AxisReadColour036
import TangentArea036

noncomputable section

open scoped BigOperators Matrix

namespace Knot036.Chart

open Gaussian
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02.Reentry983
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open private gauge_coordinate normal_projection_read from GaugeAxes036

def planeFirst : Plane →L[ℝ] Axis2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : Fin 2 =>
      (EuclideanSpace.proj (Fin.castAdd 2 i) : Plane →L[ℝ] ℝ)))

private theorem planeFirst_apply (v : Plane) (i : Fin 2) :
    planeFirst v i = v (Fin.castAdd 2 i) := rfl

private theorem normal_zero_coordinates (v : Plane) (h : normalProjection v = 0) :
    v 2 = 0 ∧ v 3 = 0 := by
  have h₂ := congrArg (fun z : Axis2 => z 0) h
  have h₃ := congrArg (fun z : Axis2 => z 1) h
  change normalProjection v 0 = 0 at h₂
  change normalProjection v 1 = 0 at h₃
  have hr := normal_projection_read v
  exact ⟨hr.1.symm.trans h₂, hr.2.symm.trans h₃⟩

theorem planeFirst_left (u : Axis2) : planeFirst (axisBase u) = u := by
  apply PiLp.ext
  intro i
  change planeFirst (axisBase u) i = u i
  rw [planeFirst_apply, axisBase, join2_left]

theorem planeFirst_right (v : Plane) (h : normalProjection v = 0) :
    axisBase (planeFirst v) = v := by
  obtain ⟨h₂, h₃⟩ := normal_zero_coordinates v h
  apply PiLp.ext
  intro i
  refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i
  · intro j
    change join2 (planeFirst v) 0 (Fin.castAdd 2 j) = v (Fin.castAdd 2 j)
    rw [join2_left, planeFirst_apply]
  · intro j
    change join2 (planeFirst v) 0 (Fin.natAdd 2 j) = v (Fin.natAdd 2 j)
    rw [join2_right]
    fin_cases j
    · exact h₂.symm
    · exact h₃.symm

theorem gauge_tangent (t : ℝ) (v : Plane) (h : normalProjection v = 0) :
    normalProjection (retained950NativeGauge t v) = 0 := by
  obtain ⟨h₂, h₃⟩ := normal_zero_coordinates v h
  have hg₂ : retained950NativeGauge t v 2 = 0 := by simp [gauge_coordinate, h₂]
  have hg₃ : retained950NativeGauge t v 3 = 0 := by simp [gauge_coordinate, h₃]
  have hr := normal_projection_read (retained950NativeGauge t v)
  apply PiLp.ext
  intro i
  fin_cases i
  · exact hr.1.trans hg₂
  · exact hr.2.trans hg₃

theorem planeFirst_det (D : Axis2 →L[ℝ] Plane) :
    (planeFirst.comp D).det =
      let e := EuclideanSpace.basisFun (Fin 2) ℝ
      D (e 0) 0 * D (e 1) 1 - D (e 0) 1 * D (e 1) 0 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let M := LinearMap.toMatrix e.toBasis e.toBasis (planeFirst.comp D).toLinearMap
  have hm (i j : Fin 2) : M i j = D (e j) (Fin.castAdd 2 i) := by
    change LinearMap.toMatrix e.toBasis e.toBasis (planeFirst.comp D).toLinearMap i j = _
    rw [LinearMap.toMatrix_apply]
    change e.toBasis.repr (planeFirst (D (e j))) i = _
    simp only [e, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      planeFirst_apply]
  calc
    (planeFirst.comp D).det = M.det :=
      (LinearMap.det_toMatrix e.toBasis (planeFirst.comp D).toLinearMap).symm
    _ = _ := by rw [Matrix.det_fin_two, hm, hm, hm, hm] <;> exact congrArg (fun r : ℝ => D (e 0) 0 * D (e 1) 1 - r) (mul_comm (D (e 1) 0) (D (e 0) 1))

theorem tangential_scalar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E ≃ₗᵢ[ℝ] AdjointModel) (T : NativeAlternating 4 2 E) (D : Axis2 →L[ℝ] Plane)
    (hd : ∀ u, normalProjection (D u) = 0) :
    formScalar036 (P (T (fun j => D ((EuclideanSpace.basisFun (Fin 2) ℝ) j)))) =
      (planeFirst.comp D).det * formScalar036 (P (T ![unit 0, unit 1])) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let v := D (e 0)
  let w := D (e 1)
  have hSlots : (fun j : Fin 2 => D (e j)) = ![v, w] := by
    funext j
    fin_cases j <;> rfl
  have hDet : (planeFirst.comp D).det = v 0 * w 1 - v 1 * w 0 := planeFirst_det D
  obtain ⟨hv₂, hv₃⟩ := normal_zero_coordinates v (hd (e 0))
  obtain ⟨hw₂, hw₃⟩ := normal_zero_coordinates w (hd (e 1))
  change formScalar036 (P (T (fun j : Fin 2 => D (e j)))) = _
  rw [hSlots, tangent_area T v w hv₂ hv₃ hw₂ hw₃, map_smul, formScalar_smul, hDet]

#print axioms planeFirst
#print axioms planeFirst_left
#print axioms planeFirst_right
#print axioms gauge_tangent
#print axioms planeFirst_det
#print axioms tangential_scalar

end Knot036.Chart

end

