import KnotHolonomy.Analysis.ChernSimonsJet
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Actual jointly C² local Chern-Simons variation

All partial derivatives are actual Fréchet derivatives evaluated on
explicit time and spatial coordinate directions. Matrix multiplication
uses the explicit Mathlib operator normed-algebra scope. The final
identity is pointwise; it does not supply global integration or Stokes,
a 3D flat connection lift, or a 4D instanton comparison.
-/

noncomputable section

open scoped Matrix Matrix.Norms.Operator
open KnotHolonomy.Analysis.ChernSimonsJet

namespace KnotHolonomy.Analysis.ChernSimonsLocalVariation

abbrev Spatial := Fin 3 → ℝ
abbrev Spacetime := ℝ × Spatial
abbrev Connection := Fin 3 → Spacetime → CMatrix

/-- Actual time tangent direction in ℝ×ℝ³. -/
def timeDirection : Spacetime := (1, 0)

/-- Actual spatial coordinate tangent direction. -/
def spatialDirection (j : Fin 3) : Spacetime := (0, Pi.single j 1)

/-- The actual trace as a real continuous-linear map, using finite dimensionality. -/
def traceCLM : CMatrix →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℝ ℂ)

@[simp] theorem traceCLM_apply (M : CMatrix) : traceCLM M = Matrix.trace M := rfl

/-- Actual coordinate-direction derivative, rather than a supplied derivative field. -/
def directionalDerivative {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : Spacetime → G) (d p : Spacetime) : G := fderiv ℝ f p d

/-- The actual product rule for the noncommutative matrix algebra. -/
theorem directionalDerivative_mul (f g : Spacetime → CMatrix) (d p : Spacetime)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    directionalDerivative (fun q => f q * g q) d p =
      directionalDerivative f d p * g p + f p * directionalDerivative g d p := by
  have he := congrArg (fun L : Spacetime →L[ℝ] CMatrix => L d)
    (hf.hasFDerivAt.mul' hg.hasFDerivAt).fderiv
  change directionalDerivative (fun q => f q * g q) d p =
    f p * directionalDerivative g d p + directionalDerivative f d p * g p at he
  exact he.trans (add_comm _ _)

/-- Trace commutes with the actual derivative by the continuous-linear chain rule. -/
theorem directionalDerivative_trace (f : Spacetime → CMatrix) (d p : Spacetime)
    (hf : DifferentiableAt ℝ f p) :
    directionalDerivative (fun q => Matrix.trace (f q)) d p =
      Matrix.trace (directionalDerivative f d p) := by
  have he := congrArg (fun L : Spacetime →L[ℝ] ℂ => L d)
    (traceCLM.hasFDerivAt.comp p hf.hasFDerivAt).fderiv
  change directionalDerivative (fun q => Matrix.trace (f q)) d p =
    traceCLM (directionalDerivative f d p) at he
  simpa only [traceCLM_apply] using he

/-- Actual C² regularity implies differentiability of each directional first derivative. -/
theorem directionalDerivative_contDiff_one (f : Spacetime → CMatrix) (d : Spacetime)
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (fun q => directionalDerivative f d q) := by
  exact (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

/-- The actual twice directional derivative is the second Fréchet derivative evaluation. -/
theorem directionalDerivative_twice (f : Spacetime → CMatrix) (u v p : Spacetime)
    (hf : ContDiff ℝ 2 f) :
    directionalDerivative (fun q => directionalDerivative f v q) u p =
      fderiv ℝ (fderiv ℝ f) p u v := by
  have hfd := (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num)
  have he := congrArg (fun L : Spacetime →L[ℝ] CMatrix => L u)
    ((hfd p).hasFDerivAt.clm_apply (hasFDerivAt_const v p)).fderiv
  change directionalDerivative (fun q => directionalDerivative f v q) u p =
    fderiv ℝ f p (0 : Spacetime) + fderiv ℝ (fderiv ℝ f) p u v at he
  simpa only [map_zero, zero_add] using he

/-- Mixed partials commute because the actual jointly C² second derivative is symmetric. -/
theorem directionalDerivative_commute (f : Spacetime → CMatrix) (u v p : Spacetime)
    (hf : ContDiff ℝ 2 f) :
    directionalDerivative (fun q => directionalDerivative f v q) u p =
      directionalDerivative (fun q => directionalDerivative f u q) v p := by
  rw [directionalDerivative_twice f u v p hf, directionalDerivative_twice f v u p hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq u v

/-- The actual additive directional product rule for any normed real module. -/
theorem directionalDerivative_add {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f g : Spacetime → G) (d p : Spacetime)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    directionalDerivative (fun q => f q + g q) d p =
      directionalDerivative f d p + directionalDerivative g d p := by
  have he := congrArg (fun L : Spacetime →L[ℝ] G => L d)
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  exact he

theorem directionalDerivative_sub {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f g : Spacetime → G) (d p : Spacetime)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    directionalDerivative (fun q => f q - g q) d p =
      directionalDerivative f d p - directionalDerivative g d p := by
  have he := congrArg (fun L : Spacetime →L[ℝ] G => L d)
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  exact he

/-- Actual multiplication of a scalar-valued derivative by a constant. -/
theorem directionalDerivative_const_mul (c : ℂ) (f : Spacetime → ℂ) (d p : Spacetime)
    (hf : DifferentiableAt ℝ f p) :
    directionalDerivative (fun q => c * f q) d p = c * directionalDerivative f d p := by
  have he := congrArg (fun L : Spacetime →L[ℝ] ℂ => L d)
    ((hasFDerivAt_const c p).mul' hf.hasFDerivAt).fderiv
  change directionalDerivative (fun q => c * f q) d p =
    c * directionalDerivative f d p + 0 * f p at he
  simpa only [zero_mul, add_zero] using he

/-- Actual cubic noncommutative product rule in the form used by CS density. -/
theorem directionalDerivative_cubic (f₀ f₁ f₂ : Spacetime → CMatrix) (d p : Spacetime)
    (h₀ : DifferentiableAt ℝ f₀ p) (h₁ : DifferentiableAt ℝ f₁ p)
    (h₂ : DifferentiableAt ℝ f₂ p) :
    directionalDerivative (fun q => f₀ q * (f₁ q * f₂ q - f₂ q * f₁ q)) d p =
      directionalDerivative f₀ d p * (f₁ p * f₂ p - f₂ p * f₁ p) +
      f₀ p * (directionalDerivative f₁ d p * f₂ p - f₂ p * directionalDerivative f₁ d p) +
      f₀ p * (f₁ p * directionalDerivative f₂ d p - directionalDerivative f₂ d p * f₁ p) := by
  rw [directionalDerivative_mul f₀ (fun q => f₁ q * f₂ q - f₂ q * f₁ q) d p h₀ ((h₁.mul h₂).sub (h₂.mul h₁))]
  rw [directionalDerivative_sub (fun q => f₁ q * f₂ q) (fun q => f₂ q * f₁ q) d p (h₁.mul h₂) (h₂.mul h₁)]
  rw [directionalDerivative_mul f₁ f₂ d p h₁ h₂, directionalDerivative_mul f₂ f₁ d p h₂ h₁]
  noncomm_ring

/-- Actual first time derivative of each coefficient. -/
def timeJet (A : Connection) (p : Spacetime) : Triple :=
  fun i => directionalDerivative (A i) timeDirection p

/-- Actual first spatial derivatives, with derivative coordinate first. -/
def spatialJet (A : Connection) (p : Spacetime) : DerivativeJet :=
  fun j k => directionalDerivative (A k) (spatialDirection j) p

/-- Actual spatial derivative of the actual time derivative. -/
def mixedJet (A : Connection) (p : Spacetime) : DerivativeJet :=
  fun j k => directionalDerivative (fun q => directionalDerivative (A k) timeDirection q)
    (spatialDirection j) p

/-- The actual CS density function, using actual first derivatives. -/
def csDensity (A : Connection) (p : Spacetime) : ℂ :=
  densityJet (fun i => A i p) (spatialJet A p)

/-- Actual curvature coefficients in the stated convention. -/
def curvature (A : Connection) (j k : Fin 3) (p : Spacetime) : CMatrix :=
  curvatureJet (fun i => A i p) (spatialJet A p) j k

/-- The actual boundary-current components whose divergence appears with a minus sign. -/
def boundaryCurrent (A : Connection) (j k : Fin 3) (p : Spacetime) : ℂ :=
  Matrix.trace (A j p * directionalDerivative (A k) timeDirection p -
    A k p * directionalDerivative (A j) timeDirection p)

/-- Actual trace composition preserves differentiability. -/
theorem differentiableAt_trace (f : Spacetime → CMatrix) (p : Spacetime)
    (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun q => Matrix.trace (f q)) p := by
  simpa only [Function.comp_def, traceCLM_apply] using traceCLM.differentiableAt.comp p hf

/-- Actual directional derivative of the explicit three-coordinate cyclic sum. -/
theorem directionalDerivative_cyclicSum
    (f : Fin 3 → Fin 3 → Fin 3 → Spacetime → ℂ) (d p : Spacetime)
    (hf : ∀ i j k, DifferentiableAt ℝ (f i j k) p) :
    directionalDerivative (fun q => cyclicSum (fun i j k => f i j k q)) d p =
      cyclicSum (fun i j k => directionalDerivative (f i j k) d p) := by
  change directionalDerivative (fun q => f 0 1 2 q + f 1 2 0 q + f 2 0 1 q) d p = _
  rw [directionalDerivative_add (fun q => f 0 1 2 q + f 1 2 0 q) (f 2 0 1) d p
      ((hf 0 1 2).add (hf 1 2 0)) (hf 2 0 1),
    directionalDerivative_add (f 0 1 2) (f 1 2 0) d p (hf 0 1 2) (hf 1 2 0)]
  rfl

/-- The actual time derivative of CS density is the proved algebraic jet variation.
All derivative relations follow from joint C² regularity. -/
theorem csDensity_time_derivative (A : Connection) (p : Spacetime)
    (hA : ∀ i, ContDiff ℝ 2 (A i)) :
    directionalDerivative (csDensity A) timeDirection p =
      variationJet (fun i => A i p) (timeJet A p) (spatialJet A p) (mixedJet A p) := by
  have ha : ∀ i, DifferentiableAt ℝ (A i) p :=
    fun i => (hA i).differentiable (by norm_num) p
  have hd : ∀ j k, DifferentiableAt ℝ
      (fun q => directionalDerivative (A k) (spatialDirection j) q) p :=
    fun j k => (directionalDerivative_contDiff_one (A k) (spatialDirection j) (hA k)).differentiable
      (by norm_num) p
  let Q : Fin 3 → Fin 3 → Fin 3 → Spacetime → ℂ := fun i j k q =>
    Matrix.trace (A i q * (directionalDerivative (A k) (spatialDirection j) q -
      directionalDerivative (A j) (spatialDirection k) q))
  let C : Spacetime → ℂ := fun q => Matrix.trace (A 0 q * (A 1 q * A 2 q - A 2 q * A 1 q))
  have hQ : ∀ i j k, DifferentiableAt ℝ (Q i j k) p := fun i j k =>
    differentiableAt_trace _ p ((ha i).mul ((hd j k).sub (hd k j)))
  have hC : DifferentiableAt ℝ C p :=
    differentiableAt_trace _ p ((ha 0).mul (((ha 1).mul (ha 2)).sub ((ha 2).mul (ha 1))))
  have hq : ∀ i j k, directionalDerivative (Q i j k) timeDirection p =
      Matrix.trace (timeJet A p i * (spatialJet A p j k - spatialJet A p k j) +
        A i p * (mixedJet A p j k - mixedJet A p k j)) := by
    intro i j k
    change directionalDerivative (fun q => Matrix.trace (A i q *
      (directionalDerivative (A k) (spatialDirection j) q -
        directionalDerivative (A j) (spatialDirection k) q))) timeDirection p = _
    rw [directionalDerivative_trace (fun q => A i q *
      (directionalDerivative (A k) (spatialDirection j) q -
        directionalDerivative (A j) (spatialDirection k) q))
      timeDirection p ((ha i).mul ((hd j k).sub (hd k j)))]
    rw [directionalDerivative_mul (A i)
      (fun q => directionalDerivative (A k) (spatialDirection j) q -
        directionalDerivative (A j) (spatialDirection k) q)
      timeDirection p (ha i) ((hd j k).sub (hd k j))]
    rw [directionalDerivative_sub
      (fun q => directionalDerivative (A k) (spatialDirection j) q)
      (fun q => directionalDerivative (A j) (spatialDirection k) q)
      timeDirection p (hd j k) (hd k j)]
    rw [directionalDerivative_commute (A k) timeDirection (spatialDirection j) p (hA k),
      directionalDerivative_commute (A j) timeDirection (spatialDirection k) p (hA j)]
    rfl
  have hc : directionalDerivative C timeDirection p =
      Matrix.trace (timeJet A p 0 * (A 1 p * A 2 p - A 2 p * A 1 p) +
        A 0 p * (timeJet A p 1 * A 2 p - A 2 p * timeJet A p 1) +
        A 0 p * (A 1 p * timeJet A p 2 - timeJet A p 2 * A 1 p)) := by
    change directionalDerivative (fun q => Matrix.trace
      (A 0 q * (A 1 q * A 2 q - A 2 q * A 1 q))) timeDirection p = _
    rw [directionalDerivative_trace (fun q => A 0 q * (A 1 q * A 2 q - A 2 q * A 1 q)) timeDirection p
      ((ha 0).mul (((ha 1).mul (ha 2)).sub ((ha 2).mul (ha 1))))]
    rw [directionalDerivative_cubic (A 0) (A 1) (A 2) timeDirection p (ha 0) (ha 1) (ha 2)]
    rfl
  change directionalDerivative (fun q => cyclicSum (fun i j k => Q i j k q) + 2 * C q)
    timeDirection p = _
  rw [directionalDerivative_add (fun q => cyclicSum (fun i j k => Q i j k q))
    (fun q => 2 * C q) timeDirection p
    (((hQ 0 1 2).add (hQ 1 2 0)).add (hQ 2 0 1)) (hC.const_mul 2)]
  rw [directionalDerivative_cyclicSum Q timeDirection p hQ,
    directionalDerivative_const_mul 2 C timeDirection p hC, hc]
  have hsum : cyclicSum (fun i j k => directionalDerivative (Q i j k) timeDirection p) =
      cyclicSum (fun i j k => Matrix.trace
        (timeJet A p i * (spatialJet A p j k - spatialJet A p k j) +
          A i p * (mixedJet A p j k - mixedJet A p k j))) := by
    apply congrArg cyclicSum
    funext i j k
    exact hq i j k
  rw [hsum]
  rfl

/-- The actual spatial derivative of the actual boundary current equals the divergence jet. -/
theorem boundaryCurrent_spatial_derivative (A : Connection) (p : Spacetime)
    (hA : ∀ i, ContDiff ℝ 2 (A i)) (i j k : Fin 3) :
    directionalDerivative (boundaryCurrent A j k) (spatialDirection i) p =
      Matrix.trace (spatialJet A p i j * timeJet A p k + A j p * mixedJet A p i k -
        spatialJet A p i k * timeJet A p j - A k p * mixedJet A p i j) := by
  have ha : ∀ l, DifferentiableAt ℝ (A l) p :=
    fun l => (hA l).differentiable (by norm_num) p
  have ht : ∀ l, DifferentiableAt ℝ
      (fun q => directionalDerivative (A l) timeDirection q) p :=
    fun l => (directionalDerivative_contDiff_one (A l) timeDirection (hA l)).differentiable
      (by norm_num) p
  change directionalDerivative (fun q => Matrix.trace
    (A j q * directionalDerivative (A k) timeDirection q -
      A k q * directionalDerivative (A j) timeDirection q)) (spatialDirection i) p = _
  rw [directionalDerivative_trace (fun q =>
    A j q * directionalDerivative (A k) timeDirection q -
      A k q * directionalDerivative (A j) timeDirection q) (spatialDirection i) p
    (((ha j).mul (ht k)).sub ((ha k).mul (ht j)))]
  rw [directionalDerivative_sub
    (fun q => A j q * directionalDerivative (A k) timeDirection q)
    (fun q => A k q * directionalDerivative (A j) timeDirection q)
    (spatialDirection i) p ((ha j).mul (ht k)) ((ha k).mul (ht j))]
  rw [directionalDerivative_mul (A j) (fun q => directionalDerivative (A k) timeDirection q)
      (spatialDirection i) p (ha j) (ht k),
    directionalDerivative_mul (A k) (fun q => directionalDerivative (A j) timeDirection q)
      (spatialDirection i) p (ha k) (ht j)]
  change Matrix.trace ((spatialJet A p i j * timeJet A p k + A j p * mixedJet A p i k) -
    (spatialJet A p i k * timeJet A p j + A k p * mixedJet A p i j)) = _
  congr 1
  abel

/-- The actual divergence, using actual spatial partial derivatives. -/
def currentDivergence (A : Connection) (p : Spacetime) : ℂ :=
  cyclicSum (fun i j k => directionalDerivative (boundaryCurrent A j k) (spatialDirection i) p)

theorem currentDivergence_eq_jet (A : Connection) (p : Spacetime)
    (hA : ∀ i, ContDiff ℝ 2 (A i)) :
    currentDivergence A p =
      divergenceJet (fun i => A i p) (timeJet A p) (spatialJet A p) (mixedJet A p) := by
  apply congrArg cyclicSum
  funext i j k
  exact boundaryCurrent_spatial_derivative A p hA i j k

/-- Genuine jointly C² pointwise CS variation, with exact negative divergence sign. -/
theorem csDensity_variation (A : Connection) (p : Spacetime)
    (hA : ∀ i, ContDiff ℝ 2 (A i)) :
    directionalDerivative (csDensity A) timeDirection p =
      2 * cyclicSum (fun i j k => Matrix.trace (timeJet A p i * curvature A j k p)) -
        currentDivergence A p := by
  rw [csDensity_time_derivative A p hA, variationJet_identity, ← currentDivergence_eq_jet A p hA]
  rfl

/-- Literal actual-partial-derivative form of the final variation identity.
The only analytic hypothesis is joint C² of the actual coefficient functions. -/
theorem pointwise_cs_variation (A : Connection) (p : Spacetime)
    (hA : ∀ i, ContDiff ℝ 2 (A i)) :
    fderiv ℝ (csDensity A) p timeDirection =
      2 * cyclicSum (fun i j k => Matrix.trace ((fderiv ℝ (A i) p timeDirection) *
        ((fderiv ℝ (A k) p (spatialDirection j)) -
          (fderiv ℝ (A j) p (spatialDirection k)) + (A j p * A k p - A k p * A j p)))) -
      cyclicSum (fun i j k => fderiv ℝ (fun q => Matrix.trace
        (A j q * (fderiv ℝ (A k) q timeDirection) -
          A k q * (fderiv ℝ (A j) q timeDirection))) p (spatialDirection i)) :=
  csDensity_variation A p hA

/-- The density definition is exactly the literal requested trace formula. -/
theorem csDensity_literal (A : Connection) (p : Spacetime) :
    csDensity A p = cyclicSum (fun i j k => Matrix.trace (A i p *
      ((fderiv ℝ (A k) p (spatialDirection j)) -
        (fderiv ℝ (A j) p (spatialDirection k))))) +
      2 * Matrix.trace (A 0 p * (A 1 p * A 2 p - A 2 p * A 1 p)) := rfl

/-- Actual pointwise flatness removes the curvature term; the divergence sign stays negative.
The hypothesis is the actual curvature equation, not a CS variation assumption. -/
theorem flat_csDensity_variation (A : Connection) (p : Spacetime)
    (hA : ∀ i, ContDiff ℝ 2 (A i)) (hflat : ∀ j k, curvature A j k p = 0) :
    fderiv ℝ (csDensity A) p timeDirection = -currentDivergence A p := by
  change directionalDerivative (csDensity A) timeDirection p = -currentDivergence A p
  rw [csDensity_variation A p hA]
  simp [cyclicSum, hflat]

end KnotHolonomy.Analysis.ChernSimonsLocalVariation







