import AxisBlocks036
import PowerAxes036

noncomputable section

open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem normalComplex_pair (z : Axis2) : normalComplexCLM z = pairComplex z := by
  change Complex.orthonormalBasisOneI.repr.symm z = _
  apply Complex.ext <;> simp [pairComplex_real, pairComplex_imag]

theorem cone_normed (m : ℕ) (v : Axis2) :
    coverMap m v = ‖v‖ • complexPower m (‖v‖⁻¹ • v) := by
  apply pairComplex.injective
  rw [← normalComplex_pair (coverMap m v), map_smul, power_complex]
  change normalComplexCLM
      (‖v‖ • Complex.orthonormalBasisOneI.repr (normalComplexCLM (‖v‖⁻¹ • v) ^ m)) = _
  rw [map_smul]
  change ‖v‖ • Complex.orthonormalBasisOneI.repr.symm
      (Complex.orthonormalBasisOneI.repr (normalComplexCLM (‖v‖⁻¹ • v) ^ m)) = _
  rw [LinearIsometryEquiv.symm_apply_apply, normalComplex_pair]

theorem cone_zero (m : ℕ) : coverMap m (0 : Axis2) = 0 := by
  rw [cone_normed, norm_zero, zero_smul]

theorem cone_real (m : ℕ) (r : ℝ) (hr : 0 < r) (v : Axis2) :
    coverMap m (r • v) = r • coverMap m v := by
  have hNorm : ‖r • v‖ = r * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hUnit : ‖r • v‖⁻¹ • (r • v) = ‖v‖⁻¹ • v := by
    rw [hNorm, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  calc
    _ = (r * ‖v‖) • complexPower m (‖v‖⁻¹ • v) := by rw [cone_normed, hUnit, hNorm]
    _ = _ := by rw [mul_smul, ← cone_normed]

theorem cone_continuous (m : ℕ) (hm : 0 < m) : Continuous (coverMap m) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  by_cases hv : v = 0
  · subst v
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro z hz
    simpa only [cone_zero, dist_zero_right, coverMap_norm] using hz
  · exact (coverMap_contDiffAt m hv).continuousAt

theorem cone_orthogonal (m : ℕ) (Q : Axis2 →L[ℝ] Axis2)
    (hn : ∀ z, ‖Q z‖ = ‖z‖) (hd : Q.det * Q.det = 1) (z : Axis2) :
    coverMap m (Q z) = turnPower m Q (coverMap m z) := by
  calc
    _ = ‖z‖ • complexPower m (Q (‖z‖⁻¹ • z)) := by rw [cone_normed, hn z, map_smul]
    _ = ‖z‖ • turnPower m Q (complexPower m (‖z‖⁻¹ • z)) :=
      congrArg (fun u : Axis2 => ‖z‖ • u) (power_orthogonal m Q hn hd (‖z‖⁻¹ • z))
    _ = _ := by rw [cone_normed, map_smul]

#print axioms cone_normed
#print axioms cone_zero
#print axioms cone_real
#print axioms cone_continuous
#print axioms cone_orthogonal

end Knot036.Chart

end

