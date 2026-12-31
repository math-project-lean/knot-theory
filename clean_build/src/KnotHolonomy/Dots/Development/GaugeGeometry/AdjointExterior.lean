import KnotHolonomy.Dots.Development.GaugeGeometry.AdjointCurvature

/-!
# Actual local adjoint exterior derivative in degrees zero and one

The degree-zero derivative is bundled as an actual continuous-linear one-form.
The degree-one expression uses the actual field derivative and commutator.
Their composition is proved to be curvature action, and hence zero at actual
flat points. These are local differential identities, not a global complex,
cohomology comparison, closed Sobolev realization, or Fredholm theorem.
-/
noncomputable section
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.GaugeGeometry

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
section Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual local covariant exterior differentiation of a matrix one-form. -/
def adjointExteriorDerivativeOne (A Ψ : E → E →L[ℝ] Matrix2) (p u w : E) : Matrix2 :=
  (fderiv ℝ Ψ p u) w - (fderiv ℝ Ψ p w) u +
    (A p u * Ψ p w - Ψ p w * A p u) - (A p w * Ψ p u - Ψ p u * A p w)

/-- Antisymmetry is a proved algebraic property of the actual expression. -/
theorem adjointExteriorDerivativeOne_swap (A Ψ : E → E →L[ℝ] Matrix2) (p u w : E) :
    adjointExteriorDerivativeOne A Ψ p u w = -adjointExteriorDerivativeOne A Ψ p w u := by
  unfold adjointExteriorDerivativeOne
  noncomm_ring

/-- Under actual differentiability, the expression is exactly the
antisymmetrized pair of the already defined actual adjoint derivatives. -/
theorem adjointExteriorDerivativeOne_eq_adjoint (A Ψ : E → E →L[ℝ] Matrix2)
    (p u w : E) (hΨ : DifferentiableAt ℝ Ψ p) :
    adjointExteriorDerivativeOne A Ψ p u w =
      adjointCovariantDerivative A (fun q => Ψ q w) p u -
        adjointCovariantDerivative A (fun q => Ψ q u) p w := by
  unfold adjointCovariantDerivative adjointExteriorDerivativeOne
  rw [form_coefficient_fderiv_apply Ψ hΨ, form_coefficient_fderiv_apply Ψ hΨ]
  noncomm_ring

/-- Actual su2-valued coefficient fields remain su2-valued under the local
covariant exterior derivative. All derivative membership is proved. -/
theorem adjointExteriorDerivativeOne_mem_su2 (A Ψ : E → E →L[ℝ] Matrix2)
    (hA : ∀ q v, A q v ∈ su2) (hΨ : ∀ q v, Ψ q v ∈ su2)
    (p u w : E) (hd : DifferentiableAt ℝ Ψ p) :
    adjointExteriorDerivativeOne A Ψ p u w ∈ su2 := by
  rw [adjointExteriorDerivativeOne_eq_adjoint A Ψ p u w hd]
  exact su2.sub_mem
    (adjointCovariantDerivative_mem_su2 A (fun q => Ψ q w) (fun q => hΨ q w) p u
      (hA p u) (hd.clm_apply (differentiableAt_const w)))
    (adjointCovariantDerivative_mem_su2 A (fun q => Ψ q u) (fun q => hΨ q u) p w
      (hA p w) (hd.clm_apply (differentiableAt_const u)))

variable [FiniteDimensional ℝ E]

/-- The actual adjoint derivative bundled as a genuine continuous-linear
one-form; linearity is proved and finite-dimensionality supplies continuity. -/
def adjointDerivativeForm (A : E → E →L[ℝ] Matrix2) (Φ : E → Matrix2) (p : E) :
    E →L[ℝ] Matrix2 := LinearMap.toContinuousLinearMap {
  toFun u := adjointCovariantDerivative A Φ p u
  map_add' := by
    intro u w
    simp only [adjointCovariantDerivative, map_add, add_mul, mul_add]
    abel
  map_smul' := by
    intro r w
    simp only [adjointCovariantDerivative, map_smul, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_add, smul_sub, RingHom.id_apply] }

@[simp] theorem adjointDerivativeForm_apply (A : E → E →L[ℝ] Matrix2) (Φ : E → Matrix2)
    (p u : E) : adjointDerivativeForm A Φ p u = adjointCovariantDerivative A Φ p u := rfl

/-- Smoothness of the whole actual adjoint derivative form field. -/
theorem adjointDerivativeForm_contDiff (A : E → E →L[ℝ] Matrix2) (Φ : E → Matrix2)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (adjointDerivativeForm A Φ) :=
  contDiff_clm_apply_iff.mpr (adjointCovariantDerivative_contDiff A Φ hA hΦ)

/-- Genuine local degree-zero square identity d_A d_A Φ = [F_A,Φ]. -/
theorem adjointExteriorDerivativeOne_derivativeForm (A : E → E →L[ℝ] Matrix2)
    (Φ : E → Matrix2) (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) (p u w : E) :
    adjointExteriorDerivativeOne A (adjointDerivativeForm A Φ) p u w =
      matrixFormCurvature A p u w * Φ p - Φ p * matrixFormCurvature A p u w := by
  rw [adjointExteriorDerivativeOne_eq_adjoint A (adjointDerivativeForm A Φ) p u w
    ((adjointDerivativeForm_contDiff A Φ hA hΦ).differentiable (by simp) p)]
  simp only [adjointDerivativeForm_apply]
  exact adjointCovariantDerivative_commutator A Φ hA hΦ p u w

/-- Actual flatness yields the local degree-zero twisted square-zero identity. -/
theorem adjointExteriorDerivativeOne_derivativeForm_zero (A : E → E →L[ℝ] Matrix2)
    (Φ : E → Matrix2) (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) (p u w : E)
    (hflat : matrixFormCurvature A p u w = 0) :
    adjointExteriorDerivativeOne A (adjointDerivativeForm A Φ) p u w = 0 := by
  rw [adjointExteriorDerivativeOne_derivativeForm A Φ hA hΦ, hflat, zero_mul, mul_zero, sub_self]

end Coordinates

attribute [local instance] boundaryPlaneAddCommGroup boundaryPlaneModule boundaryPlaneTopology

/-- The proved local twisted square-zero identity applies to the actual
accepted smooth gauged boundary connection. Its flatness input is discharged
by the genuine curvature theorem, not supplied as a new assumption. -/
theorem adjointExteriorDerivativeOne_boundaryGauge_zero (ω v : ℝ) (g : PeriodicGauge)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gaugeMatrix g)) (Φ : Plane → Matrix2)
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) (p u w : Plane) :
    adjointExteriorDerivativeOne (boundaryGaugeConnectionForm ω v g)
      (adjointDerivativeForm (boundaryGaugeConnectionForm ω v g) Φ) p u w = 0 := by
  apply adjointExteriorDerivativeOne_derivativeForm_zero _ Φ
    (boundaryGaugeConnectionForm_contDiff ω v g hg) hΦ p u w
  rw [matrixFormCurvature_boundary]
  exact boundaryGaugeCurvature_zero ω v g hg p u w

end KnotHolonomy.Dots.Development.GaugeGeometry
