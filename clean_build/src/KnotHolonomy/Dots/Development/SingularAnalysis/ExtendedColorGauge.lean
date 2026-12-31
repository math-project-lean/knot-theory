import KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneFormCoefficients
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertGauge

/-! The actual full-SU2 isometry on the existing physical four-component fiber. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane SU2HilbertTrace

/-- Each of the literal four form components carries the same actual adjoint SU2 action. -/
def extendedGauge (g : SU2) : RealForm ≃ₗᵢ[ℝ] RealForm :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin 4 => gaugeIsometry g)

@[simp] theorem extendedGauge_apply (g : SU2) (u : RealForm) (i : Fin 4) :
    extendedGauge g u i = gaugeIsometry g (u i) := rfl

theorem extendedGauge_norm (g : SU2) (u : RealForm) : ‖extendedGauge g u‖ = ‖u‖ :=
  (extendedGauge g).norm_map u

theorem extendedGauge_mul (g h : SU2) (u : RealForm) :
    extendedGauge (g * h) u = extendedGauge g (extendedGauge h u) := by
  ext i
  exact gaugeLinear_mul g h (u i)

@[simp] theorem extendedGauge_one (u : RealForm) : extendedGauge 1 u = u := by
  ext i
  exact gaugeLinear_one (u i)

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
