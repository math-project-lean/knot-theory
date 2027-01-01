import TwistTrace
import DiracCurvature
import DiagonalJet
import DiagonalBundle

/-! Relative identity contribution of the two normalized ASD symbols.
The polynomial identity holds before evaluation at zero. -/
noncomputable section
namespace Knot036.Gaussian
open Finset
open scoped Matrix BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option linter.unusedSectionVars false

theorem squareSum_eq {J : Type*} [Fintype J] [DecidableEq J] (V : Matrix J J ℝ) :
    squareSum V = Matrix.trace (V ^ 2) := by
  simp only [squareSum, pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

variable {I : Type*} [Fintype I] [DecidableEq I]

structure TwistAt (J J₀ : Jet (Fin 4 × I)) (V : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) where
  P : Fin 4 → Fin 4 → (Poly →ₗ[ℝ] Poly)
  Q : I → I → (Poly →ₗ[ℝ] Poly)
  base : ∀ K, applyRows J₀.correct 1 K = spinAct P K
  twisted : ∀ K, applyRows J.correct 1 K =
    spinAct P K + colourAct Q K + (2 : ℝ) • leftReal V K
  radial : ∀ i j r, Q i j (MvPolynomial.C r) = 0
  traceless : ∀ p, ∑ i, Q i i p = 0
  normal : ∀ p, J.correct 0 p = 0
  normal₀ : ∀ p, J₀.correct 0 p = 0

theorem TwistAt.formula {J J₀ : Jet (Fin 4 × I)} {V : Matrix (Fin 4 × I) (Fin 4 × I) ℝ}
    (d : TwistAt J J₀ V) (hc : ∀ s t, ∑ i, V (s,i) (t,i) = 0)
    (hs : ∀ i j, ∑ s, V (s,i) (s,j) = 0)
    {a : ℝ} {U U₀ : ℕ → KernelMatrix (Fin 4 × I)}
    (h : matrixSolved J.correct a U) (h₀ : matrixSolved J₀.correct a U₀) :
    transport 4 (tracePoly (U 4 - U₀ 4)) +
      tracePoly (applyRows J.correct 3 (scalarId a) - applyRows J₀.correct 3 (scalarId a)) =
      (2 * a) • (MvPolynomial.C (Matrix.trace (V ^ 2)) : Poly) := by
  have e : Separated d.P d.Q V J.correct J₀.correct :=
    ⟨d.base,d.twisted,d.radial,d.traceless,hc,hs⟩
  rw [← squareSum_eq]
  exact e.four h h₀ d.normal d.normal₀ (J.correct_zero 2) (J₀.correct_zero 2)

theorem fourth_twist {p q z : Poly} {a b c : ℝ}
    (hp : transport 4 p + z = (2 * a) • (MvPolynomial.C b : Poly))
    (hq : transport 4 q + z = (2 * a) • (MvPolynomial.C c : Poly)) :
    p - q = MvPolynomial.C (a * (1/2) * (b - c)) := by
  apply transport_injective 4 (by decide)
  rw [show transport 4 (p - q) = transport 4 p - transport 4 q from
        (transport_linear 4).map_sub p q, ← add_sub_add_right_eq_sub _ _ z, hp, hq,
        transport_C, MvPolynomial.smul_eq_C_mul,MvPolynomial.smul_eq_C_mul,
        ← map_mul, ← map_mul, ← map_sub]
  congr 1
  norm_num
  ring

local notation "a₀" => (((4 * Real.pi) ^ 2)⁻¹ : ℝ)

theorem identity_jet (A B : Fin 3 → Matrix I I ℝ)
    (hA : ∀ k, Matrix.trace (A k) = 0) (hB : ∀ k, Matrix.trace (B k) = 0)
    (J K J₀ K₀ : Jet (Fin 4 × I))
    (ds : TwistAt J J₀ (sourceSymbolCurvature A B))
    (dt : TwistAt K K₀ (targetSymbolCurvature A B))
    (hSecond : ∀ j k, (∑ u, (J.second 3 u u j k - J₀.second 3 u u j k)) =
      ∑ u, (K.second 3 u u j k - K₀.second 3 u u j k))
    (hFirst : ∀ j, (∑ u, (J.first 3 u u j - J₀.first 3 u u j)) =
      ∑ u, (K.first 3 u u j - K₀.first 3 u u j))
    (hPotential : (∑ u, (J.potential 2 u u - J₀.potential 2 u u)) =
      ∑ u, (K.potential 2 u u - K₀.potential 2 u u))
    {U V U₀ V₀ : ℕ → KernelMatrix (Fin 4 × I)}
    (hu : matrixSolved J.correct a₀ U) (hv : matrixSolved K.correct a₀ V)
    (hu₀ : matrixSolved J₀.correct a₀ U₀) (hv₀ : matrixSolved K₀.correct a₀ V₀) :
    tracePoly (U 4 - U₀ 4) - tracePoly (V 4 - V₀ 4) =
      MvPolynomial.C ((1 / (2 * Real.pi ^ 2)) * ∑ i, Matrix.trace (A i * B i)) := by
  rw [source_symbol_curvature_eq] at ds
  rw [target_symbol_curvature_eq] at dt
  have hs := ds.formula (source_curvature_color_trace A B hA hB)
    (source_curvature_symbol_trace A B) hu hu₀
  have ht := dt.formula (target_curvature_color_trace A B hA hB)
    (target_curvature_symbol_trace A B) hv hv₀
  rw [tracePoly_correct_three_sub_eq J K J₀ K₀ a₀ hSecond hFirst hPotential] at hs
  rw [fourth_twist hs ht, curvature_trace_density]

#print axioms squareSum_eq
#print axioms TwistAt.formula
#print axioms fourth_twist
#print axioms identity_jet
end Knot036.Gaussian
end
