import I07FourierCore
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.Elementwise
open MeasureTheory Filter Set

namespace P046.Composition

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Fibre (r : ℕ) := EuclideanSpace ℂ (Fin r)
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ

/-- The usual finite matrix action, bundled continuously in both arguments. -/
def action (r : ℕ) : Mat r →L[ℂ] (Fibre r →L[ℂ] Fibre r) :=
  ((Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv).toContinuousLinearMap

theorem action_apply (r : ℕ) (M : Mat r) (v : Fibre r) :
    action r M v = Matrix.toEuclideanLin M v := rfl

theorem action_mul (r : ℕ) (M N : Mat r) (v : Fibre r) :
    action r (M*N) v = action r M (action r N v) := by
  change Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ) (M*N) v =
    Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ) M
      (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ) N v)
  rw [map_mul]
  rfl

@[simp] theorem action_one (r : ℕ) (v : Fibre r) : action r 1 v = v := by
  change Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ) 1 v = v
  rw [map_one]
  rfl

def frequencyFunctional {d : ℕ} (ξ : Point d) : Point d →L[ℝ] ℂ :=
  (((2*Real.pi : ℝ) : ℂ)*Complex.I) •
    (Complex.ofRealCLM.comp (innerSL ℝ ξ))

/-- Positive inverse-Fourier exponential, with the fixed original 2π convention. -/
def phase {d : ℕ} (x ξ : Point d) : ℂ := Complex.exp (frequencyFunctional ξ x)

theorem phase_readback {d : ℕ} (x ξ : Point d) :
    phase x ξ = Complex.exp (((2*Real.pi*inner ℝ x ξ : ℝ) : ℂ)*Complex.I) := by
  unfold phase
  congr 1
  change (((2*Real.pi : ℝ) : ℂ)*Complex.I) * ((inner ℝ ξ x : ℝ) : ℂ) = _
  rw [real_inner_comm ξ x]
  simp only [Complex.ofReal_mul]
  ring

theorem phase_norm {d : ℕ} (x ξ : Point d) : ‖phase x ξ‖ = 1 := by
  rw [phase_readback]
  exact Complex.norm_exp_ofReal_mul_I _

theorem phase_hasFDerivAt {d : ℕ} (x ξ : Point d) :
    HasFDerivAt (fun y => phase y ξ) (phase x ξ • frequencyFunctional ξ) x :=
  (frequencyFunctional ξ).hasFDerivAt.cexp

def kernel {d r : ℕ} (q : Point d → Point d → Mat r)
    (f : Point d → Fibre r) (x ξ : Point d) : Fibre r :=
  phase x ξ • action r (q x ξ) (f ξ)

def kernelDerivative {d r : ℕ} (q : Point d → Point d → Mat r)
    (f : Point d → Fibre r) (x ξ : Point d) : Point d →L[ℝ] Fibre r :=
  phase x ξ •
      (((ContinuousLinearMap.apply ℂ (Fibre r) (f ξ)).comp (action r)).restrictScalars ℝ).comp
        (fderiv ℝ (fun y => q y ξ) x) +
    (phase x ξ • frequencyFunctional ξ).smulRight (action r (q x ξ) (f ξ))

/-- Differentiating the inverse-Fourier exponential and the same x-symbol.
The entire derivative of q is retained, including the spatial cutoff derivative. -/
theorem kernel_hasFDerivAt {d r : ℕ} (q : Point d → Point d → Mat r)
    (f : Point d → Fibre r) (x ξ : Point d)
    (hq : DifferentiableAt ℝ (fun y => q y ξ) x) :
    HasFDerivAt (fun y => kernel q f y ξ) (kernelDerivative q f x ξ) x := by
  let L : Mat r →L[ℝ] Fibre r :=
    ((ContinuousLinearMap.apply ℂ (Fibre r) (f ξ)).comp (action r)).restrictScalars ℝ
  have hL : HasFDerivAt (fun A : Mat r => action r A (f ξ)) L (q x ξ) := L.hasFDerivAt
  have ha : HasFDerivAt (fun y => action r (q y ξ) (f ξ))
      (L.comp (fderiv ℝ (fun y => q y ξ) x)) x := by
    exact HasFDerivAt.comp (𝕜 := ℝ) (f := fun y : Point d => q y ξ)
      (g := fun A : Mat r => action r A (f ξ)) x hL hq.hasFDerivAt
  exact (phase_hasFDerivAt x ξ).smul ha

theorem kernelDerivative_apply {d r : ℕ} (q : Point d → Point d → Mat r)
    (f : Point d → Fibre r) (x ξ v : Point d) :
    kernelDerivative q f x ξ v = phase x ξ •
      (frequencyFunctional ξ v • action r (q x ξ) (f ξ) +
        action r (fderiv ℝ (fun y => q y ξ) x v) (f ξ)) := by
  change phase x ξ • action r (fderiv ℝ (fun y => q y ξ) x v) (f ξ) +
    (phase x ξ * frequencyFunctional ξ v) • action r (q x ξ) (f ξ) = _
  rw [smul_add, smul_smul]
  exact add_comm _ _

def Op {d r : ℕ} (q : Point d → Point d → Mat r) (f : Point d → Fibre r)
    (x : Point d) : Fibre r := ∫ ξ, kernel q f x ξ

/-- This is the original matrix integral, including the original Fourier input. -/
theorem Op_original {d r : ℕ} (q : Point d → Point d → Mat r)
    (u : SchwartzMap (Point d) (Fibre r)) (x : Point d) :
    Op q (I07FourierCore.fourierInput u) x = I07FourierCore.Op q u x := by
  unfold Op I07FourierCore.Op kernel
  congr 1
  funext ξ
  rw [phase_readback]
  rfl

/-- Differentiation under the actual Fourier integral. Its assumptions are
the local finite symbol derivative domination and ordinary integrability;
the derivative formula itself is proved from the exponential product rule. -/
theorem Op_hasFDerivAt {d r : ℕ} (q : Point d → Point d → Mat r)
    (f : Point d → Fibre r) (x : Point d) (U : Set (Point d))
    (hU : U ∈ 𝓝 x) (bound : Point d → ℝ)
    (hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (kernel q f y) volume)
    (hint : Integrable (kernel q f x))
    (hdmeas : AEStronglyMeasurable (kernelDerivative q f x) volume)
    (hbound : ∀ᵐ ξ ∂volume, ∀ y ∈ U, ‖kernelDerivative q f y ξ‖ ≤ bound ξ)
    (hboundInt : Integrable bound)
    (hq : ∀ᵐ ξ ∂volume, ∀ y ∈ U, DifferentiableAt ℝ (fun z => q z ξ) y) :
    HasFDerivAt (Op q f) (∫ ξ, kernelDerivative q f x ξ) x := by
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hU hmeas hint hdmeas hbound
    hboundInt (hq.mono fun ξ hξ y hy => kernel_hasFDerivAt q f y ξ (hξ y hy))

end P046.Composition
