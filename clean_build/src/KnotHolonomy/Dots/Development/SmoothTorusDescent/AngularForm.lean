import KnotHolonomy.Dots.Development.SmoothTorusDescent.LocalLift
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# A genuine tangent-dependent one-form on the fixed actual torus

The angular one-forms are extracted from the ambient derivatives of the actual
circle coordinates. A tangent vector is first mapped to an ambient complex
velocity, then rotated by the inverse circle point and its imaginary part taken.
Thus no chart tangent vector is silently treated as a global angular coordinate.
The final su(2)-valued form is the original negative boundary connection applied
to these two angular velocities, in meridian/framed-longitude order.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold

namespace KnotHolonomy.Dots.Development.SmoothTorusDescent

open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.Development.BoundaryTransport

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

/-- The actual meridian-circle ambient coordinate is the second factor of the fixed torus. -/
def meridianCoordinate (q : TorusSource) : ℂ := (q.2 : ℂ)

/-- The actual framed-longitude ambient coordinate is the first factor of the fixed torus. -/
def longitudeCoordinate (q : TorusSource) : ℂ := (q.1 : ℂ)

theorem meridianCoordinate_contMDiff :
    ContMDiff torusModel 𝓘(ℝ, ℂ) ∞ meridianCoordinate := by
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := contMDiff_coe_sphere
  exact hcoe.comp contMDiff_snd

theorem longitudeCoordinate_contMDiff :
    ContMDiff torusModel 𝓘(ℝ, ℂ) ∞ longitudeCoordinate := by
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := contMDiff_coe_sphere
  exact hcoe.comp contMDiff_fst

/-- Rotate an ambient circle velocity back to the identity and take its angular component. -/
def circleAngularRate (z : Circle) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ ((z⁻¹ : Circle) : ℂ))

@[simp] theorem circleAngularRate_apply (z : Circle) (w : ℂ) :
    circleAngularRate z w = (((z⁻¹ : Circle) : ℂ) * w).im := rfl

/-- The global angular form has a genuine point-dependent tangent-space domain. -/
def torusAngularForm (q : TorusSource) : TangentSpace torusModel q →L[ℝ] Plane :=
  ((circleAngularRate q.2).comp (mvfderiv torusModel meridianCoordinate q)).prod
    ((circleAngularRate q.1).comp (mvfderiv torusModel longitudeCoordinate q))

/-- The descended one-form is the existing negative su(2) connection on the actual angular velocities. -/
def torusConnection (omega v : ℝ) (q : TorusSource) :
    TangentSpace torusModel q →L[ℝ] Matrix2 :=
  (constantConnection omega v).comp (torusAngularForm q)

@[simp] theorem torusConnection_apply (omega v : ℝ) (q : TorusSource)
    (u : TangentSpace torusModel q) :
    torusConnection omega v q u = constantConnection omega v (torusAngularForm q u) := rfl

/-- The actual tangent-dependent coefficients lie in the frozen real Lie algebra. -/
theorem torusConnection_mem_su2 (omega v : ℝ) (q : TorusSource) (u : TangentSpace torusModel q) :
    torusConnection omega v q u ∈ su2 :=
  constantConnection_mem_su2 omega v (torusAngularForm q u)

/-- Differentiating an actual circle exponential and extracting its angular velocity
recovers the given real linear functional. -/
theorem circleAngularRate_exp_fderiv (ℓ : Plane →L[ℝ] ℝ) (p w : Plane) :
    circleAngularRate (Circle.exp (ℓ p))
      (fderiv ℝ (fun r : Plane => (Circle.exp (ℓ r) : ℂ)) p w) = ℓ w := by
  let phase : Plane →L[ℝ] ℂ := ℓ.smulRight Complex.I
  have hd : HasFDerivAt (fun r : Plane => (Circle.exp (ℓ r) : ℂ))
      ((Circle.exp (ℓ p) : ℂ) • phase) p := by
    simpa only [phase, Circle.coe_exp, ContinuousLinearMap.smulRight_apply, Complex.real_smul]
      using phase.hasFDerivAt.cexp
  rw [hd.fderiv]
  simp only [circleAngularRate_apply, smul_apply, smul_eq_mul,
    phase, ContinuousLinearMap.smulRight_apply, Complex.real_smul]
  rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
  simp

/-- Pulling the actual meridian form through the true manifold derivative recovers dx. -/
theorem meridianAngularForm_pullback (p : Plane) (u : TangentSpace 𝓘(ℝ, Plane) p) :
    circleAngularRate ((planeToTorus p).2)
      (mvfderiv torusModel meridianCoordinate (planeToTorus p)
        (mfderiv 𝓘(ℝ, Plane) torusModel planeToTorus p u)) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p u).1 := by
  have hchain := mvfderiv_comp_apply p
    ((meridianCoordinate_contMDiff (planeToTorus p)).mdifferentiableAt (by simp))
    ((planeToTorus_contMDiff p).mdifferentiableAt (by simp)) u
  rw [← hchain, mvfderiv_eq_fderiv]
  exact circleAngularRate_exp_fderiv (ContinuousLinearMap.fst ℝ ℝ ℝ) p
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) p u)

/-- Pulling the actual framed-longitude form through the true manifold derivative recovers dy. -/
theorem longitudeAngularForm_pullback (p : Plane) (u : TangentSpace 𝓘(ℝ, Plane) p) :
    circleAngularRate ((planeToTorus p).1)
      (mvfderiv torusModel longitudeCoordinate (planeToTorus p)
        (mfderiv 𝓘(ℝ, Plane) torusModel planeToTorus p u)) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p u).2 := by
  have hchain := mvfderiv_comp_apply p
    ((longitudeCoordinate_contMDiff (planeToTorus p)).mdifferentiableAt (by simp))
    ((planeToTorus_contMDiff p).mdifferentiableAt (by simp)) u
  rw [← hchain, mvfderiv_eq_fderiv]
  exact circleAngularRate_exp_fderiv (ContinuousLinearMap.snd ℝ ℝ ℝ) p
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) p u)

/-- Exact tangent-space pullback of the global angular one-form. -/
theorem torusAngularForm_pullback (p : Plane) :
    (torusAngularForm (planeToTorus p)).comp
      (mfderiv 𝓘(ℝ, Plane) torusModel planeToTorus p) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).toContinuousLinearMap := by
  ext u
  · exact meridianAngularForm_pullback p u
  · exact longitudeAngularForm_pullback p u

/-- Exact pullback of the actual torus su(2) form is the original frozen plane connection. -/
theorem torusConnection_pullback (omega v : ℝ) (p : Plane) :
    (torusConnection omega v (planeToTorus p)).comp
      (mfderiv 𝓘(ℝ, Plane) torusModel planeToTorus p) =
      (constantConnection omega v).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).toContinuousLinearMap := by
  rw [torusConnection, ContinuousLinearMap.comp_assoc, torusAngularForm_pullback]

end KnotHolonomy.Dots.Development.SmoothTorusDescent
