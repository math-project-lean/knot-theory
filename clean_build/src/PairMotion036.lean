import Phase036

noncomputable section

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def pairRead (a b : Axis2 → ℝ) (x v : Axis2) : ℝ :=
  a x * v 0 + b x * v 1

private theorem axial_expansion (v : Axis2) :
    v = v 0 • axialBasis 0 + v 1 • axialBasis 1 := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    norm_num [axialBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private theorem linear_axial_expansion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Axis2 →L[ℝ] E) (v : Axis2) :
    L v = v 0 • L (axialBasis 0) + v 1 • L (axialBasis 1) := by
  calc
    _ = L (v 0 • axialBasis 0 + v 1 • axialBasis 1) :=
      congrArg (fun z : Axis2 => L z) (axial_expansion v)
    _ = _ := by rw [map_add, map_smul, map_smul]

private theorem pairRead_zero (a b : Axis2 → ℝ) (x : Axis2) :
    pairRead a b x (axialBasis 0) = a x := by
  norm_num [pairRead, axialBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]

private theorem pairRead_one (a b : Axis2 → ℝ) (x : Axis2) :
    pairRead a b x (axialBasis 1) = b x := by
  norm_num [pairRead, axialBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]

private theorem pair_wedge (p q r s : ℝ) (v w : Axis2) :
    (p * v 0 + q * v 1) * (w 0 * r + w 1 * s) -
        (p * w 0 + q * w 1) * (v 0 * r + v 1 * s) =
      acw v w * (s * p - r * q) := by
  unfold acw
  ring

theorem motion_change (a b c d u w : Axis2 → ℝ) (x y : Axis2) (P : Axis2 →L[ℝ] Axis2)
    (r : ℝ) (hr : r * P.det = |P.det|)
    (hw : ∀ v, fderiv ℝ u x v = fderiv ℝ w y (P v))
    (ha : ∀ v, pairRead a b x v = r * pairRead c d y (P v)) :
    movingBoundary u a b x = |P.det| * movingBoundary w c d y := by
  let p₀ := P (axialBasis 0)
  let p₁ := P (axialBasis 1)
  have hRead : pairRead c d y p₀ * fderiv ℝ w y p₁ -
      pairRead c d y p₁ * fderiv ℝ w y p₀ = P.det * movingBoundary w c d y := by
    rw [linear_axial_expansion (fderiv ℝ w y) p₀,
      linear_axial_expansion (fderiv ℝ w y) p₁]
    simp only [pairRead, smul_eq_mul]
    rw [pair_wedge]
    change acw (P (axialBasis 0)) (P (axialBasis 1)) *
      (fderiv ℝ w y (axialBasis 1) * c y - fderiv ℝ w y (axialBasis 0) * d y) = _
    rw [acw_det, movingBoundary]
  calc
    _ = pairRead a b x (axialBasis 0) * fderiv ℝ u x (axialBasis 1) -
        pairRead a b x (axialBasis 1) * fderiv ℝ u x (axialBasis 0) := by
      rw [pairRead_zero, pairRead_one, movingBoundary]
      ring
    _ = r * (pairRead c d y p₀ * fderiv ℝ w y p₁ -
        pairRead c d y p₁ * fderiv ℝ w y p₀) := by
      rw [ha (axialBasis 0), ha (axialBasis 1), hw (axialBasis 0), hw (axialBasis 1)]
      dsimp only [p₀, p₁]
      ring
    _ = _ := by rw [hRead, ← mul_assoc, hr]

theorem phase_read (t : ℝ) (f : Axis2 → Axis2) (a b : Axis2 → ℝ) (x v : Axis2) :
    pairRead (fun z => attenuation t (f z) * a z + phaseSlot f t (axialBasis 0) z)
      (fun z => attenuation t (f z) * b z + phaseSlot f t (axialBasis 1) z) x v =
      attenuation t (f x) * pairRead a b x v + phaseSlot f t v x := by
  simp only [pairRead, phaseSlot, regularPhase, linear_axial_expansion (fderiv ℝ f x) v,
    acw, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

#print axioms pairRead
#print axioms motion_change
#print axioms phase_read

end Knot036.Chart

end

