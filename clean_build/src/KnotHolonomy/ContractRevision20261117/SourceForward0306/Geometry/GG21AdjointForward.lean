import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21DiagonalAdjoint
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21RootCoefficient
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21AdjointForward
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open GG21DiagonalAdjoint GG21ScalarTransport
open MeasureTheory

def givenPhase (α : ℝ→ℝ) (t0 t : ℝ) : Circle := Circle.exp (rootPrimitive α t0 t)
def givenAdjointCurve (α : ℝ→ℝ) (t0 : ℝ) (A : AdjointModel) (t : ℝ) : AdjointModel :=
  cartanAdjoint (givenPhase α t0 t) A

theorem givenAdjointCurve_lower (α : ℝ→ℝ) (t0 : ℝ) (A : AdjointModel) (t : ℝ) :
    modelMatrix (givenAdjointCurve α t0 A t) 1 0 =
      rootScalarTransport α t0 (modelMatrix A 1 0) t := by
  rw [givenAdjointCurve,cartanAdjoint_lower]
  simp only [givenPhase,Circle.coe_exp,pow_two,rootScalarTransport,rootPhase]
  rw [← Complex.exp_add]
  congr 2
  ring

theorem givenAdjointCurve_upper (α : ℝ→ℝ) (t0 : ℝ) (A : AdjointModel) (t : ℝ) :
    modelMatrix (givenAdjointCurve α t0 A t) 0 1 =
      rootScalarTransport (fun s=>-α s) t0 (modelMatrix A 0 1) t := by
  rw [givenAdjointCurve,cartanAdjoint_upper]
  simp only [givenPhase,Circle.coe_exp,pow_two,rootScalarTransport,rootPhase,
    rootPrimitive,intervalIntegral.integral_neg,Complex.ofReal_neg]
  rw [← Complex.exp_neg,← Complex.exp_add]
  congr 2
  ring

theorem givenAdjointCurve_lower_deriv (α : ℝ→ℝ) (hα : Continuous α)
    (t0 : ℝ) (A : AdjointModel) (t : ℝ) :
    HasDerivAt (fun s=>modelMatrix (givenAdjointCurve α t0 A s) 1 0)
      ((2*Complex.I)*(α t:ℂ)*modelMatrix (givenAdjointCurve α t0 A t) 1 0) t := by
  simp only [givenAdjointCurve_lower]
  exact rootScalarTransport_hasDerivAt α hα t0 _ t

theorem givenAdjointCurve_upper_deriv (α : ℝ→ℝ) (hα : Continuous α)
    (t0 : ℝ) (A : AdjointModel) (t : ℝ) :
    HasDerivAt (fun s=>modelMatrix (givenAdjointCurve α t0 A s) 0 1)
      (-(2*Complex.I)*(α t:ℂ)*modelMatrix (givenAdjointCurve α t0 A t) 0 1) t := by
  simp only [givenAdjointCurve_upper]
  convert rootScalarTransport_hasDerivAt (fun s=>-α s) hα.neg t0 (modelMatrix A 0 1) t using 1 <;>
    push_cast <;> ring

theorem givenAdjointCurve_diagonal_deriv (α : ℝ→ℝ) (t0 : ℝ)
    (A : AdjointModel) (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun s=>modelMatrix (givenAdjointCurve α t0 A s) i i) 0 t := by
  simp only [givenAdjointCurve,cartanAdjoint_diagonal]
  exact hasDerivAt_const t _
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21AdjointForward
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21AdjointForward.givenAdjointCurve_lower_deriv
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21AdjointForward.givenAdjointCurve_upper_deriv
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21AdjointForward.givenAdjointCurve_diagonal_deriv
