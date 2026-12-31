import KnotHolonomy.Dots.Development.RepresentationDeformation.ConjugationCoboundary
import KnotHolonomy.Family.SU2Characters
import KnotHolonomy.Dots.ParameterDomain

/-!
# The actual fixed-trace meridional infinitesimal constraint

Ordinary group H1 is not automatically the fixed-meridional-conjugacy deformation
space. This file separately differentiates fixed trace, and at the existing
noncentral diagonal meridian proves the resulting velocity lies in image(Adμ-1).
It does not identify a local slice, a de Rham group, or a Hessian kernel.
-/

noncomputable section
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.RepresentationDeformation

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

-- Pin the norm-induced complex projections for the scalar trace derivative,
-- just as the accepted boundary calculus pins the matrix projections.
local instance traceComplexAddCommGroup : AddCommGroup ℂ :=
  Complex.instNormedAddCommGroup.toAddCommGroup
local instance traceComplexModule : Module ℝ ℂ :=
  instInnerProductSpaceRealComplex.toModule

variable {G : Type} [Group G]

theorem matrix_hasDerivAt_trace {f : ℝ → Matrix2} {df : Matrix2} {t : ℝ}
    (hf : HasDerivAt f df t) : HasDerivAt (fun s => Matrix.trace (f s)) (Matrix.trace df) t := by
  convert (hasDerivAt_pi.mp (hasDerivAt_pi.mp hf 0) 0).add
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hf 1) 1) using 1
  · funext s
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Pi.add_apply]
  · simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply]

theorem representationVelocity_mul_evaluation (ρ : ℝ → (G →* SU2)) (t : ℝ)
    (hρ : ∀ g, DifferentiableAt ℝ (fun s => (ρ s g : Matrix2)) t) (g : G) :
    (representationVelocity ρ t hρ g : Matrix2) * (ρ t g : Matrix2) =
      deriv (fun s => (ρ s g : Matrix2)) t := by
  have hi : (((ρ t g)⁻¹ : SU2) : Matrix2) * (ρ t g : Matrix2) = 1 := by
    change (((ρ t g)⁻¹ * ρ t g : SU2) : Matrix2) = 1
    simp
  simp only [representationVelocity_apply, mul_assoc, hi, mul_one]

/-- Differentiate the actual fixed trace, independently of any group-H1 assertion. -/
theorem fixedTrace_velocity_constraint (ρ : ℝ → (G →* SU2)) (t : ℝ)
    (hρ : ∀ g, DifferentiableAt ℝ (fun s => (ρ s g : Matrix2)) t) (μ : G)
    (htrace : ∀ s, Matrix.trace (ρ s μ : Matrix2) = Matrix.trace (ρ t μ : Matrix2)) :
    Matrix.trace ((representationVelocity ρ t hρ μ : Matrix2) * (ρ t μ : Matrix2)) = 0 := by
  rw [representationVelocity_mul_evaluation]
  have ht := matrix_hasDerivAt_trace (hρ μ).hasDerivAt
  have heq : (fun s => Matrix.trace (ρ s μ : Matrix2)) =
      fun _ => Matrix.trace (ρ t μ : Matrix2) := funext htrace
  rw [heq] at ht
  exact ht.unique (hasDerivAt_const t _)

/-- The actual linear map whose range is the infinitesimal conjugacy orbit. -/
def adjointDifference (U : SU2) : su2 →ₗ[ℝ] su2 := adjointLinear U - LinearMap.id

theorem adjointDifference_trace_constraint (U : SU2) (Y : su2) :
    Matrix.trace (((adjointDifference U Y : su2) : Matrix2) * (U : Matrix2)) = 0 := by
  change Matrix.trace (((U : Matrix2) * (Y : Matrix2) * ((U⁻¹ : SU2) : Matrix2) - (Y : Matrix2)) *
    (U : Matrix2)) = 0
  have hi : ((U⁻¹ : SU2) : Matrix2) * (U : Matrix2) = 1 := by
    change ((U⁻¹ * U : SU2) : Matrix2) = 1
    simp
  simp only [sub_mul, mul_assoc, hi, mul_one, Matrix.trace_sub]
  rw [Matrix.trace_mul_comm]
  exact sub_self _

theorem offdiagMatrix_sub (z w : ℂ) : X z - X w = X (z - w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X]
  all_goals ring

/-- The actual adjoint meridional action multiplies the upper-right entry by d². -/
theorem adjoint_meridian_offdiag (θ : ℝ) (z : ℂ) :
    (adjointLinear (Family.SU2Characters.meridian θ) ⟨X z, X_mem_su2 z⟩ : Matrix2) =
      X ((diagonalMeridian θ) ^ 2 * z) := by
  change (Family.SU2Characters.meridianMatrix θ) * X z *
    (Family.SU2Characters.meridianMatrix θ)ᴴ = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Family.SU2Characters.meridianMatrix, X, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose, pow_two] <;> ring

/-- Noncentrality makes the actual offdiagonal adjoint difference invertible. -/
theorem diagonalMeridian_sq_sub_one_ne_zero (θ : ℝ) (hθ : Real.sin θ ≠ 0) :
    (diagonalMeridian θ) ^ 2 - 1 ≠ 0 := by
  intro h
  have hs : (diagonalMeridian θ) ^ 2 = 1 := sub_eq_zero.mp h
  rcases (sq_eq_one_iff).mp hs with hp | hn
  · have hi := congrArg Complex.im hp
    exact hθ (by simpa [diagonalMeridian, Complex.sin_ofReal_re] using hi)
  · have hi := congrArg Complex.im hn
    exact hθ (by simpa [diagonalMeridian, Complex.sin_ofReal_re] using hi)

theorem trace_coordinate_meridian (θ : ℝ) (p : ℝ × ℂ) :
    Matrix.trace (coordinateMatrix p * Family.SU2Characters.meridianMatrix θ) =
      ((-2 * p.1 * Real.sin θ : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [Matrix.trace, Fin.sum_univ_two, coordinateMatrix,
      Family.SU2Characters.meridianMatrix, diagonalMeridian, Complex.mul_re,
      Complex.mul_im]
  all_goals ring

/-- For a noncentral diagonal meridian, fixed-trace tangency is precisely image(Adμ-1).
This is a proved finite-dimensional condition on the existing su2 carrier. -/
theorem mem_range_adjointDifference_meridian_iff (θ : ℝ) (hθ : Real.sin θ ≠ 0) (A : su2) :
    A ∈ LinearMap.range (adjointDifference (Family.SU2Characters.meridian θ)) ↔
      Matrix.trace ((A : Matrix2) * Family.SU2Characters.meridianMatrix θ) = 0 := by
  constructor
  · rintro ⟨Y, rfl⟩
    exact adjointDifference_trace_constraint (Family.SU2Characters.meridian θ) Y
  · intro ht
    have hc := coordinateMatrix_matrixCoordinates A
    have ht' : ((-2 * (matrixCoordinates A).1 * Real.sin θ : ℝ) : ℂ) = 0 := by
      rw [← trace_coordinate_meridian, hc]
      exact ht
    have hr : -2 * (matrixCoordinates A).1 * Real.sin θ = 0 := by
      simpa only [Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re ht'
    have hp : (matrixCoordinates A).1 = 0 := by
      have hmul := (mul_eq_zero.mp hr).resolve_right hθ
      linarith
    have hoff : (A : Matrix2) = X (matrixCoordinates A).2 := by
      calc
        (A : Matrix2) = coordinateMatrix (matrixCoordinates A) := hc.symm
        _ = X (matrixCoordinates A).2 := by rw [coordinateMatrix_eq, hp, zero_smul, zero_add]
    let z := (matrixCoordinates A).2
    let w := z / ((diagonalMeridian θ) ^ 2 - 1)
    refine ⟨⟨X w, X_mem_su2 w⟩, ?_⟩
    apply Subtype.ext
    change (adjointLinear (Family.SU2Characters.meridian θ) ⟨X w, X_mem_su2 w⟩ : Matrix2) -
      X w = (A : Matrix2)
    rw [adjoint_meridian_offdiag, offdiagMatrix_sub, hoff]
    congr 1
    dsimp [w, z]
    field_simp [diagonalMeridian_sq_sub_one_ne_zero θ hθ]

/-- A real fixed-trace representation curve at a specified noncentral meridian
satisfies the infinitesimal conjugacy-orbit restriction on its actual cocycle. -/
theorem fixedTrace_velocity_mem_adjointRange (ρ : ℝ → (G →* SU2)) (t : ℝ)
    (hρ : ∀ g, DifferentiableAt ℝ (fun s => (ρ s g : Matrix2)) t) (μ : G) (θ : ℝ)
    (hθ : Real.sin θ ≠ 0) (hμ : ρ t μ = Family.SU2Characters.meridian θ)
    (htrace : ∀ s, Matrix.trace (ρ s μ : Matrix2) = Matrix.trace (ρ t μ : Matrix2)) :
    representationVelocity ρ t hρ μ ∈ LinearMap.range (adjointDifference (ρ t μ)) := by
  rw [hμ]
  apply (mem_range_adjointDifference_meridian_iff θ hθ _).mpr
  simpa only [hμ, Family.SU2Characters.meridian_coe] using
    fixedTrace_velocity_constraint ρ t hρ μ htrace

/-- The receiver's whole open holonomy domain gives a noncentral meridian.
This uses 0<ω<1/2, independently of the smaller negative-T chamber. -/
theorem holonomyParameter_sin_ne_zero (ω : Dots.Interface.HolonomyParameter) :
    Real.sin (2 * Real.pi * (ω : ℝ)) ≠ 0 := by
  apply ne_of_gt
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos (mul_pos (by norm_num) Real.pi_pos) ω.property.1
  · nlinarith [ω.property.2, Real.pi_pos]

/-- Direct specialization to the fixed receiver holonomy subtype, while retaining
the actual meridian normal-form and fixed-trace hypotheses. -/
theorem fixedHolonomy_velocity_mem_adjointRange (ρ : ℝ → (G →* SU2)) (t : ℝ)
    (hρ : ∀ g, DifferentiableAt ℝ (fun s => (ρ s g : Matrix2)) t) (μ : G)
    (ω : Dots.Interface.HolonomyParameter)
    (hμ : ρ t μ = Family.SU2Characters.meridian (2 * Real.pi * (ω : ℝ)))
    (htrace : ∀ s, Matrix.trace (ρ s μ : Matrix2) = Matrix.trace (ρ t μ : Matrix2)) :
    representationVelocity ρ t hρ μ ∈ LinearMap.range (adjointDifference (ρ t μ)) :=
  fixedTrace_velocity_mem_adjointRange ρ t hρ μ (2 * Real.pi * (ω : ℝ))
    (holonomyParameter_sin_ne_zero ω) hμ htrace

end KnotHolonomy.Dots.Development.RepresentationDeformation
