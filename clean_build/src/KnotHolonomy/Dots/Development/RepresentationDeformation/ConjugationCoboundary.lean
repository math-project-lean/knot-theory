import KnotHolonomy.Dots.Development.RepresentationDeformation.CurveCocycle

/-!
# Actual conjugation curves give the correct adjoint coboundary

For U(t₀)=1 and X=U'(t₀), differentiating U(t)ρ(g)U(t)⁻¹ and taking
the right logarithmic derivative gives X-Ad(ρ(g))X. Mathlib uses
d₀₁(X)(g)=Ad(ρ(g))X-X, so the resulting coboundary is d₀₁(-X).
The family, derivatives, cocycle and H1 quotient are all the actual objects.
-/

noncomputable section
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.RepresentationDeformation

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

variable {G : Type} [Group G]

/-- A genuine family of group representations obtained by group conjugation. -/
def conjugateFamily (ρ : G →* SU2) (U : ℝ → SU2) (s : ℝ) : G →* SU2 :=
  (MulAut.conj (U s)).toMonoidHom.comp ρ

@[simp] theorem conjugateFamily_apply (ρ : G →* SU2) (U : ℝ → SU2) (s : ℝ) (g : G) :
    conjugateFamily ρ U s g = U s * ρ g * (U s)⁻¹ := rfl

theorem conjugateFamily_at_identity (ρ : G →* SU2) (U : ℝ → SU2)
    (t : ℝ) (hU : U t = 1) : conjugateFamily ρ U t = ρ := by
  ext g
  simp [hU]

/-- The actual conjugated evaluations are differentiable, including the inverse.
Special-unitary inverse is literally conjugate transpose. -/
theorem conjugateFamily_differentiable (ρ : G →* SU2) (U : ℝ → SU2) (t : ℝ)
    (hU : DifferentiableAt ℝ (fun s => (U s : Matrix2)) t) :
    ∀ g, DifferentiableAt ℝ (fun s => (conjugateFamily ρ U s g : Matrix2)) t := by
  intro g
  have hi := matrix_hasDerivAt_conjTranspose hU.hasDerivAt
  have hp := matrix_hasDerivAt_mul
    (matrix_hasDerivAt_mul hU.hasDerivAt (hasDerivAt_const t (ρ g : Matrix2))) hi
  exact hp.differentiableAt

/-- Actual tangent to an SU2 curve through identity, in the frozen su2. -/
def identityCurveTangent (U : ℝ → SU2) (t : ℝ)
    (hU : DifferentiableAt ℝ (fun s => (U s : Matrix2)) t) (h1 : U t = 1) : su2 :=
  ⟨deriv (fun s => (U s : Matrix2)) t,
    su2_curve_derivative_mem_of_identity U hU.hasDerivAt h1⟩

/-- Derive the conjugation velocity from the actual product/conjugate-transpose rules. -/
theorem conjugateFamily_velocity (ρ : G →* SU2) (U : ℝ → SU2) (t : ℝ)
    (hU : DifferentiableAt ℝ (fun s => (U s : Matrix2)) t) (h1 : U t = 1) (g : G) :
    representationVelocity (conjugateFamily ρ U) t
      (conjugateFamily_differentiable ρ U t hU) g =
        identityCurveTangent U t hU h1 - adjointLinear (ρ g) (identityCurveTangent U t hU h1) := by
  have hmatrix : (U t : Matrix2) = 1 := congrArg (fun V : SU2 => (V : Matrix2)) h1
  have hskew : (deriv (fun s => (U s : Matrix2)) t)ᴴ =
      -deriv (fun s => (U s : Matrix2)) t :=
    (su2_curve_derivative_mem_of_identity U hU.hasDerivAt h1).1
  have hp := matrix_hasDerivAt_mul
    (matrix_hasDerivAt_mul hU.hasDerivAt (hasDerivAt_const t (ρ g : Matrix2)))
    (matrix_hasDerivAt_conjTranspose hU.hasDerivAt)
  have hd : HasDerivAt (fun s => (conjugateFamily ρ U s g : Matrix2))
      (deriv (fun s => (U s : Matrix2)) t * (ρ g : Matrix2) -
        (ρ g : Matrix2) * deriv (fun s => (U s : Matrix2)) t) t := by
    change HasDerivAt (fun s => (U s : Matrix2) * (ρ g : Matrix2) * (U s : Matrix2)ᴴ) _ t
    simpa only [hmatrix, Matrix.conjTranspose_one, mul_zero, add_zero,
      one_mul, mul_one, hskew, mul_neg, ← sub_eq_add_neg] using hp
  apply Subtype.ext
  change deriv (fun s => (conjugateFamily ρ U s g : Matrix2)) t *
      ((conjugateFamily ρ U t g)⁻¹ : SU2) =
    deriv (fun s => (U s : Matrix2)) t -
      (ρ g : Matrix2) * deriv (fun s => (U s : Matrix2)) t * ((ρ g)⁻¹ : SU2)
  rw [hd.deriv, conjugateFamily_at_identity ρ U t h1]
  have hinv : (ρ g : Matrix2) * ((ρ g)⁻¹ : SU2) = 1 := by
    change ((ρ g * (ρ g)⁻¹ : SU2) : Matrix2) = 1
    simp
  simp only [sub_mul, mul_assoc, hinv, mul_one]

/-- The sign is -X because Mathlib defines d₀₁(X)=Ad(ρ)X-X. -/
theorem conjugateFamily_velocity_eq_coboundary (ρ : G →* SU2) (U : ℝ → SU2) (t : ℝ)
    (hU : DifferentiableAt ℝ (fun s => (U s : Matrix2)) t) (h1 : U t = 1) :
    representationVelocity (conjugateFamily ρ U) t (conjugateFamily_differentiable ρ U t hU) =
      groupCohomology.d₀₁ (adjointRep ρ) (-identityCurveTangent U t hU h1) := by
  funext g
  rw [conjugateFamily_velocity ρ U t hU h1 g]
  change _ = adjointLinear (ρ g) (-identityCurveTangent U t hU h1) -
    (-identityCurveTangent U t hU h1)
  rw [map_neg]
  abel

/-- The actual differentiated conjugation curve as Mathlib's existing B¹. -/
def conjugationCoboundary (ρ : G →* SU2) (U : ℝ → SU2) (t : ℝ)
    (hU : DifferentiableAt ℝ (fun s => (U s : Matrix2)) t) (h1 : U t = 1) :
    groupCohomology.coboundaries₁ (adjointRep ρ) :=
  ⟨representationVelocity (conjugateFamily ρ U) t (conjugateFamily_differentiable ρ U t hU),
    ⟨-identityCurveTangent U t hU h1, (conjugateFamily_velocity_eq_coboundary ρ U t hU h1).symm⟩⟩

/-- Canonical Mathlib inclusion of this actual coboundary into Z¹. -/
def conjugationCocycle (ρ : G →* SU2) (U : ℝ → SU2) (t : ℝ)
    (hU : DifferentiableAt ℝ (fun s => (U s : Matrix2)) t) (h1 : U t = 1) :
    groupCohomology.cocycles₁ (adjointRep ρ) :=
  groupCohomology.coboundariesToCocycles₁ (adjointRep ρ) (conjugationCoboundary ρ U t hU h1)

@[simp] theorem conjugationCocycle_apply (ρ : G →* SU2) (U : ℝ → SU2) (t : ℝ)
    (hU : DifferentiableAt ℝ (fun s => (U s : Matrix2)) t) (h1 : U t = 1) (g : G) :
    conjugationCocycle ρ U t hU h1 g =
      representationVelocity (conjugateFamily ρ U) t (conjugateFamily_differentiable ρ U t hU) g := rfl

/-- Actual infinitesimal conjugations vanish under Mathlib's actual H¹ quotient. -/
theorem conjugation_H1_zero (ρ : G →* SU2) (U : ℝ → SU2) (t : ℝ)
    (hU : DifferentiableAt ℝ (fun s => (U s : Matrix2)) t) (h1 : U t = 1) :
    groupCohomology.H1π (adjointRep ρ) (conjugationCocycle ρ U t hU h1) = 0 := by
  apply (groupCohomology.H1π_eq_zero_iff (conjugationCocycle ρ U t hU h1)).mpr
  exact (conjugationCoboundary ρ U t hU h1).property

end KnotHolonomy.Dots.Development.RepresentationDeformation
