import I07OriginalCoverDensity

/-! Exact logarithmic derivative of the original I06 sqrt-density factor. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff

namespace I07OriginalDensityLogDerivative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open I07FirstOrderTransport I07OriginalCoverDensity

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface disk)

include hS in
theorem sqrtDensity_log_derivative (j : Fin 4) (x : Model 4) :
    (sqrtDensity S s x)⁻¹ * coordinateDerivative (sqrtDensity S s) j x =
      (1 / 2 : ℝ) * (density S s x)⁻¹ * coordinateDerivative (density S s) j x := by
  have hd : DifferentiableAt ℝ (density S s) x :=
    (density_contDiff S hS s).differentiable (by simp) x
  have hp : 0 < density S s x := density_positive S s x
  have hs : Real.sqrt (density S s x) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hsq : (Real.sqrt (density S s x)) ^ 2 = density S s x := Real.sq_sqrt hp.le
  unfold coordinateDerivative sqrtDensity
  rw [(hd.hasFDerivAt.sqrt hp.ne').fderiv]
  simp only [smul_apply, smul_eq_mul]
  rw [← hsq]
  field_simp [hs]
  rw [Real.sq_sqrt (sq_nonneg _)]

end I07OriginalDensityLogDerivative
