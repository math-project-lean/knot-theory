import KnotHolonomy.Analysis.SU2AngularConnection
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The negative boundary normal form and the SU(2) angular sign bridge

The literal normal form has coefficients `(-ω H, -v H)`. Its meridian
adjoint covariant derivative induces scalar shift `-2ω`. Actual complex
conjugation converts this to the positive shift and preserves the actual
circle L² norm, proving the offdiagonal boundary estimate. The diagonal
zero mode is excluded from that estimate. An actual special-unitary
transport solves the negative-connection parallel equation and yields
upper meridian eigenvalue `exp(2π i ω)`. No 3D flat lift or 4D comparison
is asserted.
-/

noncomputable section

open scoped Matrix Matrix.Norms.Elementwise
open MeasureTheory
open KnotHolonomy.Analysis.TwistedCircleGap
open KnotHolonomy.Analysis.SU2AngularConnection

namespace KnotHolonomy.Analysis.SU2BoundaryAngular

attribute [local instance] LieRing.ofAssociativeRing

/-- The actual two coefficient matrices of `A = -H(ω dx + v dy)`. -/
def boundaryNormalForm (ω v : ℝ) : su2 × su2 :=
  (angularConnection (-ω), angularConnection (-v))

/-- Evaluation on a real coordinate tangent vector is the literal negative normal form. -/
theorem boundaryNormalForm_evaluate (ω v dx dy : ℝ) :
    dx • ((boundaryNormalForm ω v).1 : Matrix2) +
      dy • ((boundaryNormalForm ω v).2 : Matrix2) = -(ω * dx + v * dy) • H := by
  change dx • ((-ω) • H) + dy • ((-v) • H) = _
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

/-- The meridian adjoint covariant derivative in the negative boundary convention. -/
def boundaryMeridianDerivative (ω : ℝ) (A dA : Matrix2) : Matrix2 :=
  dA - ω • (H * A - A * H)

/-- This is exactly differentiation by the literal boundary connection coefficient. -/
theorem boundaryMeridianDerivative_eq_literal (ω v : ℝ) (A dA : Matrix2) :
    boundaryMeridianDerivative ω A dA =
      dA + ⁅((boundaryNormalForm ω v).1 : Matrix2), A⁆ := by
  change dA - ω • ⁅H, A⁆ = dA + ⁅(-ω) • H, A⁆
  rw [smul_lie, neg_smul, sub_eq_add_neg]

/-- The frozen positive-convention definition is preserved; the parameter changes sign. -/
theorem boundaryMeridianDerivative_eq_negative_parameter (ω : ℝ) (A dA : Matrix2) :
    boundaryMeridianDerivative ω A dA = angularCovariantDerivative (-ω) A dA := by
  simp only [boundaryMeridianDerivative, angularCovariantDerivative, neg_smul, sub_eq_add_neg]

/-- The literal negative connection has scalar angular shift `-2ω`. -/
theorem boundaryMeridianDerivative_X (ω : ℝ) (z dz : ℂ) :
    boundaryMeridianDerivative ω (X z) (X dz) =
      X (dz - Complex.I * ((2 * ω : ℝ) : ℂ) * z) := by
  rw [boundaryMeridianDerivative_eq_negative_parameter, angularCovariantDerivative_X]
  congr 1
  push_cast
  ring

section Circle

variable (T : ℝ)

/-- Actual pointwise conjugation of a continuous circle map. -/
def circleConj (z : C(AddCircle T, ℂ)) : C(AddCircle T, ℂ) :=
  ⟨fun t => star (z t), continuous_star.comp z.continuous⟩

@[simp] theorem circleConj_apply (z : C(AddCircle T, ℂ)) (t : AddCircle T) :
    circleConj T z t = star (z t) := rfl

@[simp] theorem circleConj_circleConj (z : C(AddCircle T, ℂ)) :
    circleConj T (circleConj T z) = z := by
  apply ContinuousMap.ext
  intro t
  exact star_star (z t)

/-- The actual negative scalar twist of a value and derivative map. -/
def negativeScalarDerivative (α : ℝ) (z dz : C(AddCircle T, ℂ)) : C(AddCircle T, ℂ) :=
  dz - (Complex.I * (α : ℂ)) • z

/-- Actual conjugation interchanges the negative and positive scalar shifts. -/
theorem circleConj_negativeScalarDerivative (α : ℝ) (z dz : C(AddCircle T, ℂ)) :
    circleConj T (negativeScalarDerivative T α z dz) =
      circleConj T dz + (Complex.I * (α : ℂ)) • circleConj T z := by
  apply ContinuousMap.ext
  intro t
  change star (dz t - Complex.I * (α : ℂ) * z t) =
    star (dz t) + Complex.I * (α : ℂ) * star (z t)
  simp

/-- Conjugation preserves the actual Haar L² norm of continuous circle functions. -/
theorem norm_toCircleL2_circleConj [Fact (0 < T)] (z : C(AddCircle T, ℂ)) :
    ‖toCircleL2 T (circleConj T z)‖ = ‖toCircleL2 T z‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  have hc : (toCircleL2 T (circleConj T z) : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      (circleConj T z : AddCircle T → ℂ) :=
    ContinuousMap.coeFn_toLp AddCircle.haarAddCircle (𝕜 := ℂ) (circleConj T z)
  have hz : (toCircleL2 T z : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      (z : AddCircle T → ℂ) :=
    ContinuousMap.coeFn_toLp AddCircle.haarAddCircle (𝕜 := ℂ) z
  filter_upwards [hc, hz] with t hct hzt
  rw [hct, hzt]
  exact norm_star (z t)

/-- The actual matrix-valued circle derivative uses the literal negative boundary coefficient. -/
def boundaryMeridianCircleDerivative (ω v : ℝ) (A dA : C(AddCircle T, Matrix2)) :
    C(AddCircle T, Matrix2) :=
  dA + (ContinuousMap.const (AddCircle T) ((boundaryNormalForm ω v).1 : Matrix2) * A -
    A * ContinuousMap.const (AddCircle T) ((boundaryNormalForm ω v).1 : Matrix2))

@[simp] theorem boundaryMeridianCircleDerivative_apply (ω v : ℝ)
    (A dA : C(AddCircle T, Matrix2)) (t : AddCircle T) :
    boundaryMeridianCircleDerivative T ω v A dA t =
      boundaryMeridianDerivative ω (A t) (dA t) :=
  (boundaryMeridianDerivative_eq_literal ω v (A t) (dA t)).symm

/-- The actual boundary circle connection is the negative scalar twist in offdiagonal coordinates. -/
theorem boundaryMeridianCircleDerivative_offdiagCircle (ω v : ℝ)
    (z dz : C(AddCircle T, ℂ)) :
    boundaryMeridianCircleDerivative T ω v (offdiagCircle T z) (offdiagCircle T dz) =
      offdiagCircle T (negativeScalarDerivative T (2 * ω) z dz) := by
  apply ContinuousMap.ext
  intro t
  rw [boundaryMeridianCircleDerivative_apply]
  exact boundaryMeridianDerivative_X ω (z t) (dz t)

/-- The actual matrix derivative obeys the negative boundary connection formula. -/
theorem circle_boundary_covariant_deriv_X (ω : ℝ) (z dz : C(AddCircle T, ℂ))
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => z (s : AddCircle T))
      (dz (t : AddCircle T)) t) (t : ℝ) :
    boundaryMeridianDerivative ω (offdiagCircle T z (t : AddCircle T))
      (deriv (fun s : ℝ => offdiagCircle T z (s : AddCircle T)) t) =
      X (dz (t : AddCircle T) - Complex.I * ((2 * ω : ℝ) : ℂ) * z (t : AddCircle T)) := by
  have hd := (circle_hasDerivAt_offdiagCircle T z dz hderiv t).deriv
  exact (congrArg (boundaryMeridianDerivative ω (offdiagCircle T z (t : AddCircle T))) hd).trans
    (boundaryMeridianDerivative_X ω _ _)

end Circle

/-- Negative scalar twisting has exactly the same gap as the positive shift. -/
theorem circleC1_negativeScalar_lower_bound [Fact (0 < 2 * Real.pi)]
    {a b α : ℝ} (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Icc a b)
    (z dz : C(AddCircle (2 * Real.pi), ℂ))
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => z (s : AddCircle (2 * Real.pi)))
      (dz (t : AddCircle (2 * Real.pi))) t) :
    intervalGap a b * ‖toCircleL2 (2 * Real.pi) z‖ ≤
      ‖toCircleL2 (2 * Real.pi) (negativeScalarDerivative (2 * Real.pi) α z dz)‖ := by
  have hcderiv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => circleConj (2 * Real.pi) z (s : AddCircle (2 * Real.pi)))
        (circleConj (2 * Real.pi) dz (t : AddCircle (2 * Real.pi))) t :=
    fun t => (hderiv t).star
  have hg := circleC1_raw_twisted_lower_bound ha hb hα
    (circleConj (2 * Real.pi) z) (circleConj (2 * Real.pi) dz) hcderiv
  rw [norm_toCircleL2_circleConj,
    ← circleConj_negativeScalarDerivative, norm_toCircleL2_circleConj] at hg
  exact hg

/-- The literal boundary normal form has the offdiagonal gap `min(2a,1-2b)`.
This makes no estimate on the diagonal zero mode. -/
theorem circleC1_literal_boundary_lower_bound [Fact (0 < 2 * Real.pi)]
    {a b ω v : ℝ} (ha : 0 < a) (hb : b < 1 / 2) (hω : ω ∈ Set.Icc a b)
    (z dz : C(AddCircle (2 * Real.pi), ℂ))
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => z (s : AddCircle (2 * Real.pi)))
      (dz (t : AddCircle (2 * Real.pi))) t) :
    intervalGap (2 * a) (2 * b) *
      upperRightL2Norm (2 * Real.pi) (offdiagCircle (2 * Real.pi) z) ≤
      upperRightL2Norm (2 * Real.pi)
        (boundaryMeridianCircleDerivative (2 * Real.pi) ω v
          (offdiagCircle (2 * Real.pi) z) (offdiagCircle (2 * Real.pi) dz)) := by
  rw [boundaryMeridianCircleDerivative_offdiagCircle]
  apply circleC1_negativeScalar_lower_bound (by linarith) (by linarith) _ z dz hderiv
  exact ⟨by linarith [hω.1], by linarith [hω.2]⟩

/-- The diagonal constant section remains a zero mode; the gap is offdiagonal only. -/
@[simp] theorem boundaryMeridianDerivative_diagonal_zero (ω : ℝ) :
    boundaryMeridianDerivative ω H 0 = 0 := by
  simp [boundaryMeridianDerivative]

/-- The diagonal zero mode is an actual nonzero matrix. -/
theorem H_ne_zero : H ≠ 0 := by
  intro h
  have hentry := congrArg (fun M : Matrix2 => M 0 0) h
  simp [H] at hentry

/-- The phase of the positive upper diagonal parallel transport entry. -/
def transportPhase (ω t : ℝ) : ℂ := Complex.I * (ω : ℂ) * (t : ℂ)

@[simp] theorem star_transportPhase (ω t : ℝ) :
    star (transportPhase ω t) = -transportPhase ω t := by
  simp [transportPhase]

/-- The actual diagonal parallel transport matrix for `A = -ωH dt`. -/
def boundaryTransportMatrix (ω t : ℝ) : Matrix2 :=
  !![Complex.exp (transportPhase ω t), 0; 0, Complex.exp (-transportPhase ω t)]

@[simp] theorem star_exp_transportPhase (ω t : ℝ) :
    star (Complex.exp (transportPhase ω t)) = Complex.exp (-transportPhase ω t) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  exact congrArg Complex.exp (star_transportPhase ω t)

@[simp] theorem star_exp_neg_transportPhase (ω t : ℝ) :
    star (Complex.exp (-transportPhase ω t)) = Complex.exp (transportPhase ω t) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  change star (-transportPhase ω t) = transportPhase ω t
  rw [star_neg, star_transportPhase, neg_neg]

@[simp] theorem exp_transportPhase_mul_exp_neg (ω t : ℝ) :
    Complex.exp (transportPhase ω t) * Complex.exp (-transportPhase ω t) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-- The explicit transport is actually special unitary at every time. -/
theorem boundaryTransportMatrix_mem_SU2 (ω t : ℝ) :
    boundaryTransportMatrix ω t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    have hreverse : Complex.exp (-transportPhase ω t) * Complex.exp (transportPhase ω t) = 1 := by
      rw [mul_comm]
      exact exp_transportPhase_mul_exp_neg ω t
    fin_cases i <;> fin_cases j <;>
      simp [boundaryTransportMatrix, hreverse]
  · rw [Matrix.det_fin_two]
    simp [boundaryTransportMatrix]

/-- The same transport as an actual SU(2) group element. -/
def boundaryTransport (ω t : ℝ) : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨boundaryTransportMatrix ω t, boundaryTransportMatrix_mem_SU2 ω t⟩

/-- The initial transport matrix is the actual identity. -/
@[simp] theorem boundaryTransportMatrix_zero (ω : ℝ) : boundaryTransportMatrix ω 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [boundaryTransportMatrix, transportPhase]

/-- The actual matrix derivative is `ω H P`, with the required positive transport sign. -/
theorem hasDerivAt_boundaryTransportMatrix (ω t : ℝ) :
    HasDerivAt (boundaryTransportMatrix ω) (ω • (H * boundaryTransportMatrix ω t)) t := by
  have hphase : HasDerivAt (fun s : ℝ => transportPhase ω s) (Complex.I * (ω : ℂ)) t := by
    simpa [transportPhase] using
      HasDerivAt.const_mul (Complex.I * (ω : ℂ)) (hasDerivAt_id t).ofReal_comp
  have hminus : HasDerivAt (fun s : ℝ => -transportPhase ω s) (-(Complex.I * (ω : ℂ))) t :=
    hphase.neg
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [boundaryTransportMatrix, H, Complex.real_smul, mul_assoc, mul_comm, mul_left_comm]
      using hphase.cexp
  · simpa [boundaryTransportMatrix, H] using (hasDerivAt_const t (0 : ℂ))
  · simpa [boundaryTransportMatrix, H] using (hasDerivAt_const t (0 : ℂ))
  · simpa [boundaryTransportMatrix, H, Complex.real_smul, mul_assoc, mul_comm, mul_left_comm]
      using hminus.cexp

/-- This actual SU(2) transport solves `P' + A_x P = 0` for the literal negative boundary normal form. -/
theorem boundaryTransport_parallel_equation (ω v t : ℝ) :
    deriv (boundaryTransportMatrix ω) t +
      ((boundaryNormalForm ω v).1 : Matrix2) * boundaryTransportMatrix ω t = 0 := by
  have hd := (hasDerivAt_boundaryTransportMatrix ω t).deriv
  calc
    _ = ω • (H * boundaryTransportMatrix ω t) +
        ((boundaryNormalForm ω v).1 : Matrix2) * boundaryTransportMatrix ω t :=
      congrArg (fun M : Matrix2 => M +
        ((boundaryNormalForm ω v).1 : Matrix2) * boundaryTransportMatrix ω t) hd
    _ = 0 := by
      change ω • (H * boundaryTransportMatrix ω t) +
        ((-ω) • H) * boundaryTransportMatrix ω t = 0
      rw [Algebra.smul_mul_assoc, neg_smul, add_neg_cancel]

/-- The boundary meridian transport after one angular period, as an actual SU(2) element. -/
def boundaryMeridianHolonomy (ω : ℝ) : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  boundaryTransport ω (2 * Real.pi)

/-- The literal negative connection has upper eigenvalue `exp(2π i ω)`. -/
theorem boundaryMeridianHolonomy_upper_entry (ω : ℝ) :
    (boundaryMeridianHolonomy ω : Matrix2) 0 0 =
      Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I * (ω : ℂ)) := by
  change Complex.exp (transportPhase ω (2 * Real.pi)) = _
  congr 1
  simp only [transportPhase]
  ring

/-- The lower diagonal eigenvalue is the inverse, `exp(-2π i ω)`. -/
theorem boundaryMeridianHolonomy_lower_entry (ω : ℝ) :
    (boundaryMeridianHolonomy ω : Matrix2) 1 1 =
      Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) * Complex.I * (ω : ℂ))) := by
  change Complex.exp (-transportPhase ω (2 * Real.pi)) = _
  congr 1
  simp only [transportPhase]
  ring

/-- The upper diagonal value really acts as an eigenvalue on the standard vector. -/
theorem boundaryMeridianHolonomy_upper_eigenvector (ω : ℝ) :
    Matrix.mulVec (boundaryMeridianHolonomy ω : Matrix2) (![1, 0] : Fin 2 → ℂ) =
      Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I * (ω : ℂ)) • (![1, 0] : Fin 2 → ℂ) := by
  ext i
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      boundaryMeridianHolonomy, boundaryTransport, boundaryTransportMatrix] using
      boundaryMeridianHolonomy_upper_entry ω
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      boundaryMeridianHolonomy, boundaryTransport, boundaryTransportMatrix]

end KnotHolonomy.Analysis.SU2BoundaryAngular



