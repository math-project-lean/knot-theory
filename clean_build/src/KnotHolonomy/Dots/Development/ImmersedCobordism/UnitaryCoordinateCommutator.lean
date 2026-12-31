import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupChartLineConnection
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The literal commutator of a unitary scalar connection operator

This differentiates the operator twice; a connection coefficient is not
called curvature merely by choosing a name for its exterior derivative.
-/
noncomputable section
open Set Function
open scoped ContDiff
set_option maxHeartbeats 1200000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def unitaryCoordinateDerivative (a : E → E →L[ℝ] ℝ) (g : E → ℂ) (h x : E) : ℂ :=
  fderiv ℝ g x h + Complex.I * (a x h : ℝ) * g x

theorem unitaryCoordinateDerivative_fderiv (a : E → E →L[ℝ] ℝ) (g : E → ℂ) (h x k : E)
    (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g) :
    fderiv ℝ (unitaryCoordinateDerivative a g h) x k =
      fderiv ℝ (fderiv ℝ g) x k h +
        Complex.I * (a x h : ℝ) * fderiv ℝ g x k +
        Complex.I * (fderiv ℝ a x k h : ℝ) * g x := by
  have hfg : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hD := (hfg.differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const (x := x) h)
  have hA := (ha.differentiable (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const (x := x) h)
  have hC := (Complex.ofRealCLM.hasFDerivAt.comp x hA).const_smul Complex.I
  have hd := hD.add (hC.mul (hg.differentiable (by simp) x).hasFDerivAt)
  change HasFDerivAt (unitaryCoordinateDerivative a g h) _ x at hd
  rw [hd.fderiv]
  change (fderiv ℝ g x 0 + fderiv ℝ (fderiv ℝ g) x k h) +
    (Complex.I * (a x h : ℝ) * fderiv ℝ g x k +
      g x * (Complex.I * ((a x 0 + fderiv ℝ a x k h : ℝ) : ℂ))) = _
  simp only [map_zero, zero_add]
  ring

theorem unitaryCoordinateDerivative_smooth (a : E → E →L[ℝ] ℝ) (g : E → ℂ) (h : E)
    (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (unitaryCoordinateDerivative a g h) := by
  have hfg : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hD := hfg.clm_apply (contDiff_const (c := h))
  have hA := Complex.ofRealCLM.contDiff.comp (ha.clm_apply (contDiff_const (c := h)))
  exact hD.add ((hA.const_smul Complex.I).mul hg)

def unitaryCoordinateCommutator (a : E → E →L[ℝ] ℝ) (g : E → ℂ) (h k x : E) : ℂ :=
  unitaryCoordinateDerivative a (unitaryCoordinateDerivative a g k) h x -
    unitaryCoordinateDerivative a (unitaryCoordinateDerivative a g h) k x

theorem unitaryCoordinateCommutator_eq (a : E → E →L[ℝ] ℝ) (g : E → ℂ) (h k x : E)
    (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g) :
    unitaryCoordinateCommutator a g h k x =
      Complex.I * ((fderiv ℝ a x h k - fderiv ℝ a x k h : ℝ) : ℂ) * g x := by
  unfold unitaryCoordinateCommutator
  simp only [unitaryCoordinateDerivative]
  rw [unitaryCoordinateDerivative_fderiv a g k x h ha hg,
    unitaryCoordinateDerivative_fderiv a g h x k ha hg]
  have hs := (hg.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) h k
  change fderiv ℝ (fderiv ℝ g) x h k = fderiv ℝ (fderiv ℝ g) x k h at hs
  rw [hs]
  simp only [Complex.ofReal_sub]
  ring

end KnotHolonomy.Dots.Development.ImmersedCobordism
