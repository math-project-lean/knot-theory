import AffineFour
import AffineZero
import AffineDelta

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1350000
set_option linter.unusedSectionVars false

open scoped Matrix BigOperators

namespace Knot036.Gaussian

variable {I : Type*} [Fintype I] [DecidableEq I]

structure AffineTwist (J J₀ : Jet (Fin 4 × I)) (V : Matrix (Fin 4 × I) (Fin 4 × I) ℝ)
    (F : Fin 6 → Matrix I I ℝ) where
  pure : Jet (Fin 4)
  zero_second_eq : J.second 0 = J₀.second 0
  zero_first_eq : J.first 0 = J₀.first 0
  zero_second_spin : ∀ s t i j a b,
    J₀.second 0 (s, i) (t, j) a b = if i = j then pure.second 0 s t a b else 0
  zero_first_spin : ∀ s t i j a,
    J₀.first 0 (s, i) (t, j) a = if i = j then pure.first 0 s t a else 0
  b2 : ∀ s t i j a b, J₀.second 1 (s, i) (t, j) a b = if i = j then pure.second 1 s t a b else 0
  b1 : ∀ s t i j a, J₀.first 1 (s, i) (t, j) a = if i = j then pure.first 1 s t a else 0
  b0 : ∀ s t i j, J₀.potential 0 (s, i) (t, j) = if i = j then pure.potential 0 s t else 0
  t2 : ∀ u v a b, J.second 1 u v a b = J₀.second 1 u v a b
  t1 : ∀ s t i j k, J.first 1 (s, i) (t, j) k - J₀.first 1 (s, i) (t, j) k =
    if s = t then radialField (skewSix F) k i j else 0
  t0 : ∀ u v, J.potential 0 u v - J₀.potential 0 u v = MvPolynomial.C (V u v)
  delta_second : ∀ s t j k, ∑ i : I,
    (J.second 2 (s, i) (t, i) j k - J₀.second 2 (s, i) (t, i) j k) = 0
  delta_first : ∀ s t j, ∑ i : I,
    (J.first 2 (s, i) (t, i) j - J₀.first 2 (s, i) (t, i) j) = 0
  delta_potential : ∀ s t, ∑ i : I,
    (J.potential 1 (s, i) (t, i) - J₀.potential 1 (s, i) (t, i)) = 0

theorem AffineTwist.formula {J J₀ : Jet (Fin 4 × I)} {V : Matrix (Fin 4 × I) (Fin 4 × I) ℝ}
    {F : Fin 6 → Matrix I I ℝ} (d : AffineTwist J J₀ V F)
    (hF : ∀ p, Matrix.trace (F p) = 0)
    (hc : ∀ s t, ∑ i, V (s, i) (t, i) = 0)
    (hs : ∀ i j, ∑ s, V (s, i) (s, j) = 0)
    {a : ℝ} {U U₀ : ℕ → KernelMatrix (Fin 4 × I)}
    (h : matrixSolved J.correct a U) (h₀ : matrixSolved J₀.correct a U₀) :
    transport 4 (tracePoly (U 4 - U₀ 4)) +
      tracePoly (applyRows J.correct 3 (scalarId a) - applyRows J₀.correct 3 (scalarId a)) =
      (2 * a) • (MvPolynomial.C (Matrix.trace (V ^ 2)) : Poly) := by
  let P := spinOperator d.pure
  let Q := radialAct (radialField (skewSix F))
  let D := spinZero d.pure
  have hb : ∀ K, applyRows J₀.correct 1 K = spinAct P K :=
    base_spin_rows d.pure J₀ d.b2 d.b1 d.b0
  have ht : ∀ K, applyRows J.correct 1 K =
      spinAct P K + colourAct Q K + (2 : ℝ) • leftReal V K := by
    intro K
    rw [twist_rows J J₀ (radialField (skewSix F)) V _ (radialAct_apply _) d.t2 d.t1 d.t0 K, hb]
  have hSep : Separated P Q V J.correct J₀.correct :=
    ⟨hb, ht, radialAct_const _ (radialField_radial _ (skewSix_skew F)),
      radialAct_trace _ (radialField_trace _ (skewSix_trace F hF)), hc, hs⟩
  have hz₀ (K : KernelMatrix (Fin 4 × I)) : applyRows J₀.correct 0 K = spinAct D K :=
    zero_spin_rows d.pure J₀ d.zero_second_spin d.zero_first_spin K
  have hz (K : KernelMatrix (Fin 4 × I)) : applyRows J.correct 0 K = spinAct D K :=
    (zero_rows_congr J J₀ d.zero_second_eq d.zero_first_eq K).trans (hz₀ K)
  have hδ (K : KernelMatrix (Fin 4 × I)) (hK : PureRows K) :
      ColourFree (applyRows J.correct 2 K - applyRows J₀.correct 2 K) :=
    delta_pure d.delta_second d.delta_first d.delta_potential hK
  rw [← squareSum_eq]
  exact hSep.affine_four h h₀ D hz hz₀ hδ

#print axioms AffineTwist
#print axioms AffineTwist.formula

end Knot036.Gaussian
end
