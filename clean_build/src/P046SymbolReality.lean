import P046CompositionCalculus
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E08ConjugateIntegral
import Mathlib.Analysis.Calculus.FDeriv.Equiv

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open MeasureTheory Filter Set
open scoped Topology BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier

namespace P046.SymbolReality

open I07FourierCore

/-- Literal entrywise complex conjugation, bundled as a real continuous
linear equivalence. It has no transpose in its action on the actual matrix. -/
def matrixConjugate (r : ℕ) : Mat r ≃L[ℝ] Mat r :=
  ContinuousLinearEquiv.piCongrRight (fun _ : Fin r =>
    ContinuousLinearEquiv.piCongrRight (fun _ : Fin r => Complex.conjCLE))

theorem matrixConjugate_apply (r : ℕ) (A : Mat r) (i j : Fin r) :
    matrixConjugate r A i j = star (A i j) := rfl

theorem matrixConjugate_smul (r : ℕ) (c : ℂ) (A : Mat r) :
    matrixConjugate r (c • A) = star c • matrixConjugate r A := by
  ext i j
  simp only [matrixConjugate_apply, Matrix.smul_apply, smul_eq_mul, star_mul']

theorem matrixConjugate_mul (r : ℕ) (A B : Mat r) :
    matrixConjugate r (A*B) = matrixConjugate r A * matrixConjugate r B := by
  ext i j
  simp only [matrixConjugate_apply, Matrix.mul_apply, star_sum, star_mul']

/-- The original total nonsingular inverse commutes with entrywise conjugation,
including singular matrices where the original inverse is defined as zero. -/
theorem matrixConjugate_inverse (r : ℕ) (A : Mat r) :
    matrixConjugate r A⁻¹ = (matrixConjugate r A)⁻¹ := by
  change (A⁻¹)ᴴᵀ = (Aᴴᵀ)⁻¹
  rw [Matrix.conjTranspose_nonsing_inv, Matrix.transpose_nonsing_inv]

theorem matrixConjugate_complexify (r : ℕ) (A : Matrix (Fin r) (Fin r) ℝ) :
    matrixConjugate r (complexifyMatrix A) = complexifyMatrix A := by
  ext i j
  simp only [matrixConjugate_apply, complexifyMatrix, Matrix.map_apply, Complex.star_def,
    Complex.conj_ofReal]

/-- The fixed positive `2πi` principal symbol has conjugate-reflection reality. -/
theorem principal_reality {d r : ℕ}
    (C : Fin d → Point d → Matrix (Fin r) (Fin r) ℝ) (x η : Point d) :
    p1dag (complexifyCoefficients C) x (-η) =
      matrixConjugate r (p1dag (complexifyCoefficients C) x η) := by
  unfold p1dag
  rw [matrixConjugate_smul, map_sum]
  simp only [matrixConjugate_smul, complexifyCoefficients, matrixConjugate_complexify]
  simp only [PiLp.neg_apply, Complex.ofReal_neg, star_mul', Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I]
  simp only [neg_smul, Finset.sum_neg_distrib, smul_neg, mul_neg]

theorem inversePrincipal_reality {d r : ℕ}
    (C : Fin d → Point d → Matrix (Fin r) (Fin r) ℝ) (x η : Point d) :
    inversePrincipal (complexifyCoefficients C) x (-η) =
      matrixConjugate r (inversePrincipal (complexifyCoefficients C) x η) := by
  unfold inversePrincipal
  by_cases hη : η = 0
  · simp [hη]
  · simp only [neg_eq_zero, hη, ite_false]
    rw [principal_reality, matrixConjugate_inverse]

/-- The exact I07 cutoff branch is retained. Only its real even value is used. -/
theorem q_reality {d r : ℕ}
    (C : Fin d → Point d → Matrix (Fin r) (Fin r) ℝ)
    (χ ρ : Point d → ℝ) (hρ : ∀ η, ρ (-η) = ρ η) (x η : Point d) :
    q (complexifyCoefficients C) χ ρ x (-η) =
      matrixConjugate r (q (complexifyCoefficients C) χ ρ x η) := by
  unfold q
  rw [hρ]
  by_cases hz : ρ η = 0
  · simp [hz]
  · simp only [hz, ite_false, matrixConjugate_smul, Complex.star_def, Complex.conj_ofReal]
    rw [inversePrincipal_reality]

/-- Real continuous linear conjugation commutes with the actual spatial
Fréchet derivative, also at points where the total derivative is zero. -/
theorem q_fderiv_reality {d r : ℕ}
    (C : Fin d → Point d → Matrix (Fin r) (Fin r) ℝ)
    (χ ρ : Point d → ℝ) (hρ : ∀ η, ρ (-η) = ρ η) (x η v : Point d) :
    fderiv ℝ (fun y => q (complexifyCoefficients C) χ ρ y (-η)) x v =
      matrixConjugate r (fderiv ℝ (fun y => q (complexifyCoefficients C) χ ρ y η) x v) := by
  have heq : (fun y => q (complexifyCoefficients C) χ ρ y (-η)) =
      (matrixConjugate r) ∘ (fun y => q (complexifyCoefficients C) χ ρ y η) :=
    funext fun y => q_reality C χ ρ hρ y η
  rw [heq, (matrixConjugate r).comp_fderiv]
  rfl

theorem q_spatialPartial_reality {d r : ℕ}
    (C : Fin d → Point d → Matrix (Fin r) (Fin r) ℝ)
    (χ ρ : Point d → ℝ) (hρ : ∀ η, ρ (-η) = ρ η) (j : Fin d) (x η : Point d) :
    spatialPartial (q (complexifyCoefficients C) χ ρ) j x (-η) =
      matrixConjugate r (spatialPartial (q (complexifyCoefficients C) χ ρ) j x η) :=
  q_fderiv_reality C χ ρ hρ x η (EuclideanSpace.single j 1)

/-- Both the original coefficient derivative term and zeroth-order term
retain reality in the exact remainder symbol b. -/
theorem b_reality {d r : ℕ}
    (C : Fin d → Point d → Matrix (Fin r) (Fin r) ℝ)
    (C₀ : Point d → Matrix (Fin r) (Fin r) ℝ)
    (χ ρ : Point d → ℝ) (hρ : ∀ η, ρ (-η) = ρ η) (x η : Point d) :
    b (complexifyCoefficients C) (fun x => complexifyMatrix (C₀ x)) χ ρ x (-η) =
      matrixConjugate r
        (b (complexifyCoefficients C) (fun x => complexifyMatrix (C₀ x)) χ ρ x η) := by
  unfold b
  rw [map_add, map_sum]
  simp only [matrixConjugate_mul, complexifyCoefficients, matrixConjugate_complexify,
    q_spatialPartial_reality C χ ρ hρ, q_reality C χ ρ hρ]

/-- Literal finite coordinate action, using the E08 coefficient conjugation. -/
theorem action_conjugate (r : ℕ) (A : Mat r) (v : ComplexCoefficient r) :
    Composition.action r (matrixConjugate r A) (coefficientConjugate r v) =
      coefficientConjugate r (Composition.action r A v) := by
  ext i
  rw [coefficientConjugate_apply]
  change matrixAction (matrixConjugate r A) (coefficientConjugate r v) i =
    star (matrixAction A v i)
  simp only [matrixAction_coordinates, matrixConjugate_apply, coefficientConjugate_apply,
    star_sum, star_mul']

theorem q_action_reality {d r : ℕ}
    (C : Fin d → Point d → Matrix (Fin r) (Fin r) ℝ)
    (χ ρ : Point d → ℝ) (hρ : ∀ η, ρ (-η) = ρ η) (x η : Point d)
    (v : ComplexCoefficient r) :
    Composition.action r (q (complexifyCoefficients C) χ ρ x (-η)) (coefficientConjugate r v) =
      coefficientConjugate r (Composition.action r (q (complexifyCoefficients C) χ ρ x η) v) := by
  rw [q_reality C χ ρ hρ, action_conjugate]

theorem b_action_reality {d r : ℕ}
    (C : Fin d → Point d → Matrix (Fin r) (Fin r) ℝ)
    (C₀ : Point d → Matrix (Fin r) (Fin r) ℝ)
    (χ ρ : Point d → ℝ) (hρ : ∀ η, ρ (-η) = ρ η) (x η : Point d)
    (v : ComplexCoefficient r) :
    Composition.action r
      (b (complexifyCoefficients C) (fun x => complexifyMatrix (C₀ x)) χ ρ x (-η))
      (coefficientConjugate r v) =
      coefficientConjugate r (Composition.action r
        (b (complexifyCoefficients C) (fun x => complexifyMatrix (C₀ x)) χ ρ x η) v) := by
  rw [b_reality C C₀ χ ρ hρ, action_conjugate]

end P046.SymbolReality
