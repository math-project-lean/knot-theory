import PolarReference036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

namespace Knot036.Membrane

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

def stereoValue (b : Bool) (ε : ℝ) (z : ℂ) : E₂ :=
  (2 / (1 + ε * (poleModel b z) 2)) • !₂[(poleModel b z) 0, ε * (poleModel b z) 1]

def stereoSlope (b : Bool) (ε : ℝ) : ℂ →L[ℝ] E₂ :=
  ((-2 * ε * reflSign b) • Complex.imCLM).smulRight (EuclideanSpace.single 0 1) +
    ((2 * ε) • Complex.reCLM).smulRight (EuclideanSpace.single 1 1)

theorem stereoSlope_apply (b : Bool) (ε : ℝ) (v : ℂ) :
    stereoSlope b ε v = !₂[-2 * ε * reflSign b * v.im, 2 * ε * v.re] := by
  apply (WithLp.ext_iff 2).mpr
  funext j
  fin_cases j <;>
    norm_num [stereoSlope, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
      PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul]

private def stereoNumerator (ε : ℝ) : E₃ →L[ℝ] E₂ :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single 1 ε)

private theorem stereoNumerator_apply (ε : ℝ) (q : E₃) :
    stereoNumerator ε q = !₂[q 0, ε * q 1] := by
  apply (WithLp.ext_iff 2).mpr
  funext j
  fin_cases j <;>
    norm_num [stereoNumerator, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
      PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul, mul_comm]

theorem stereoValue_deriv (b : Bool) (ε : ℝ) :
    HasFDerivAt (stereoValue b ε) (stereoSlope b ε) 0 := by
  let p := poleModel b
  let D := fderiv ℝ p (0 : ℂ)
  let L := stereoNumerator ε
  have hp : HasFDerivAt p D (0 : ℂ) := (poleModel_diff b).hasFDerivAt
  have h0 : p 0 = !₂[reflSign b, 0, 0] := by
    simp [p, poleModel]
  have hD (v : ℂ) : D v = !₂[0, v.re, v.im] := poleModel_deriv b v
  have hComp : (EuclideanSpace.proj (2 : Fin 3)).comp D = Complex.imCLM := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun q : E₃ => q 2) (hD v)
  have hCoord : HasFDerivAt (fun z : ℂ => p z 2) Complex.imCLM (0 : ℂ) := by
    simpa only [Function.comp_def, hComp] using!
      (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp (0 : ℂ) hp
  have hDen : HasFDerivAt (fun z : ℂ => 1 + ε * p z 2)
      (ε • Complex.imCLM) (0 : ℂ) := by
    simpa only [zero_add] using!
      (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (0 : ℂ)).add (hCoord.const_mul ε)
  have hDen0 : 1 + ε * p 0 2 = 1 := by
    rw [h0]
    simp
  have hOuter : HasDerivAt (fun r : ℝ => 2 / r) (-2) (1 + ε * p 0 2) := by
    rw [hDen0]
    simpa [div_eq_mul_inv] using!
      (hasDerivAt_inv (by norm_num : (1 : ℝ) ≠ 0)).const_mul (2 : ℝ)
  have hScale : HasFDerivAt (fun z : ℂ => 2 / (1 + ε * p z 2))
      ((-2 * ε) • Complex.imCLM) (0 : ℂ) := by
    simpa only [Function.comp_def, smul_smul] using! hOuter.comp_hasFDerivAt (0 : ℂ) hDen
  have hNumerator : HasFDerivAt (fun z : ℂ => !₂[p z 0, ε * p z 1])
      (L.comp D) (0 : ℂ) := by
    simpa only [L, Function.comp_def, stereoNumerator_apply] using! L.hasFDerivAt.comp (0 : ℂ) hp
  have hScale0 : 2 / (1 + ε * p 0 2) = 2 := by rw [hDen0, div_one]
  have hNumerator0 : (!₂[p 0 0, ε * p 0 1] : E₂) = !₂[reflSign b, 0] := by
    rw [h0]
    simp
  have hSlope : (2 : ℝ) • (L.comp D) +
      ((-2 * ε) • Complex.imCLM).smulRight (!₂[reflSign b, 0] : E₂) =
      stereoSlope b ε := by
    apply ContinuousLinearMap.ext
    intro v
    rw [stereoSlope_apply]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      hD, L, stereoNumerator_apply]
    apply (WithLp.ext_iff 2).mpr
    funext j
    fin_cases j <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have h := hScale.smul hNumerator
  rw [hScale0, hNumerator0, hSlope] at h
  exact h

#print axioms stereoValue
#print axioms stereoSlope
#print axioms stereoSlope_apply
#print axioms stereoValue_deriv
end Knot036.Membrane
end
