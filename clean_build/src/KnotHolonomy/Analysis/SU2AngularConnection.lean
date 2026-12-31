import KnotHolonomy.Analysis.TwistedCircleGap
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The actual SU(2) angular connection and its offdiagonal scalar shift

The Lie algebra is the real Lie subalgebra of actual skew-Hermitian,
trace-zero complex 2×2 matrices. Matrix commutators and actual real
matrix derivatives prove that the connection `ω H` induces scalar
shift `2ω` on the offdiagonal component. The L² estimate below uses
the explicitly defined upper-right component norm. It is an angular
circle model and makes no four-dimensional cone/cylinder assertion.
-/

noncomputable section

open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.TwistedCircleGap

namespace KnotHolonomy.Analysis.SU2AngularConnection

abbrev Matrix2 := Matrix (Fin 2) (Fin 2) ℂ

attribute [local instance] LieRing.ofAssociativeRing

/-- The actual real Lie algebra of skew-Hermitian trace-zero 2×2 matrices. -/
def su2 : LieSubalgebra ℝ Matrix2 where
  carrier := {A | Aᴴ = -A ∧ Matrix.trace A = 0}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    exact ⟨by rw [Matrix.conjTranspose_add, hA.1, hB.1]; abel,
      by simp [Matrix.trace_add, hA.2, hB.2]⟩
  smul_mem' := by
    intro r A hA
    exact ⟨by simp [Matrix.conjTranspose_smul, hA.1],
      by simp [Matrix.trace_smul, hA.2]⟩
  lie_mem' := by
    intro A B hA hB
    change (A * B - B * A)ᴴ = -(A * B - B * A) ∧ _
    constructor
    · simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hA.1, hB.1,
        neg_mul_neg, neg_sub]
    · rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]

@[simp] theorem mem_su2 (A : Matrix2) :
    A ∈ su2 ↔ Aᴴ = -A ∧ Matrix.trace A = 0 := Iff.rfl

/-- The diagonal angular generator, with eigenvalues `i` and `-i`. -/
def H : Matrix2 := !![Complex.I, 0; 0, -Complex.I]

/-- The actual offdiagonal skew-Hermitian matrix with upper-right entry `z`. -/
def X (z : ℂ) : Matrix2 := !![0, z; -star z, 0]

/-- Explicit real diagonal plus complex offdiagonal coordinates. -/
def coordinateMatrix (p : ℝ × ℂ) : Matrix2 :=
  !![Complex.I * (p.1 : ℂ), p.2; -star p.2, -Complex.I * (p.1 : ℂ)]

@[simp] theorem H_mem_su2 : H ∈ su2 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [H, Matrix.conjTranspose]
  · simp [H, Matrix.trace, Fin.sum_univ_two]

@[simp] theorem X_mem_su2 (z : ℂ) : X z ∈ su2 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Matrix.conjTranspose]
  · simp [X, Matrix.trace, Fin.sum_univ_two]

@[simp] theorem coordinateMatrix_mem_su2 (p : ℝ × ℂ) : coordinateMatrix p ∈ su2 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coordinateMatrix, Matrix.conjTranspose]
  · simp [coordinateMatrix, Matrix.trace, Fin.sum_univ_two]

/-- The coordinates give the actual diagonal/offdiagonal direct sum. -/
theorem coordinateMatrix_eq (p : ℝ × ℂ) : coordinateMatrix p = p.1 • H + X p.2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coordinateMatrix, H, X, Complex.real_smul] <;> ring

/-- Recover the diagonal imaginary coordinate and the upper-right coordinate. -/
def matrixCoordinates (A : Matrix2) : ℝ × ℂ := ((A 0 0).im, A 0 1)

@[simp] theorem matrixCoordinates_coordinateMatrix (p : ℝ × ℂ) :
    matrixCoordinates (coordinateMatrix p) = p := by
  ext <;> simp [matrixCoordinates, coordinateMatrix]

/-- Every actual skew-Hermitian trace-zero matrix has these coordinates. -/
theorem coordinateMatrix_matrixCoordinates (A : su2) :
    coordinateMatrix (matrixCoordinates A) = (A : Matrix2) := by
  have hstar := A.property.1
  have htrace := A.property.2
  have h00 := congrArg (fun M : Matrix2 => M 0 0) hstar
  have h10 := congrArg (fun M : Matrix2 => M 1 0) hstar
  have hre : ((A : Matrix2) 0 0).re = 0 := by
    have hr := congrArg Complex.re h00
    simp [Matrix.conjTranspose] at hr
    linarith
  have hdiag : Complex.I * (((A : Matrix2) 0 0).im : ℂ) = (A : Matrix2) 0 0 := by
    apply Complex.ext <;> simp [hre]
  have hoff : -(star ((A : Matrix2) 0 1)) = (A : Matrix2) 1 0 := by
    simp [Matrix.conjTranspose] at h10
    exact neg_eq_iff_eq_neg.mpr h10
  have hsum : (A : Matrix2) 0 0 + (A : Matrix2) 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using htrace
  ext i j
  fin_cases i <;> fin_cases j
  · exact hdiag
  · rfl
  · exact hoff
  · change -Complex.I * (((A : Matrix2) 0 0).im : ℂ) = (A : Matrix2) 1 1
    calc
      _ = -(Complex.I * (((A : Matrix2) 0 0).im : ℂ)) := by ring
      _ = -(A : Matrix2) 0 0 := congrArg Neg.neg hdiag
      _ = (A : Matrix2) 1 1 := by linear_combination -hsum

/-- Actual real-linear direct-sum coordinates on the SU(2) Lie algebra. -/
def coordinateEquiv : (ℝ × ℂ) ≃ₗ[ℝ] su2 where
  toFun p := ⟨coordinateMatrix p, coordinateMatrix_mem_su2 p⟩
  invFun A := matrixCoordinates A
  left_inv := matrixCoordinates_coordinateMatrix
  right_inv A := Subtype.ext (coordinateMatrix_matrixCoordinates A)
  map_add' p q := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coordinateMatrix, mul_add]
    abel
  map_smul' r p := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coordinateMatrix, Complex.real_smul, mul_comm, mul_left_comm]

/-- The adjoint angular action has the actual factor `2` on the offdiagonal component. -/
theorem H_commutator_X (z : ℂ) : H * X z - X z * H = X (2 * Complex.I * z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, X] <;> ring

/-- The same equality in the actual matrix Lie bracket. -/
theorem H_lie_X (z : ℂ) : ⁅H, X z⁆ = X (2 * Complex.I * z) :=
  H_commutator_X z

/-- The actual matrix connection applied to a value and its derivative. -/
def angularCovariantDerivative (ω : ℝ) (A dA : Matrix2) : Matrix2 :=
  dA + ω • (H * A - A * H)

/-- Matrix covariant differentiation is exactly scalar twisting by `2ω`. -/
theorem angularCovariantDerivative_X (ω : ℝ) (z dz : ℂ) :
    angularCovariantDerivative ω (X z) (X dz) =
      X (dz + Complex.I * ((2 * ω : ℝ) : ℂ) * z) := by
  rw [angularCovariantDerivative, H_commutator_X]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X, Complex.real_smul] <;> ring

/-- Differentiation of the actual matrix curve, entrywise and in the elementwise norm. -/
theorem hasDerivAt_X {z : ℝ → ℂ} {dz : ℂ} {t : ℝ} (hz : HasDerivAt z dz t) :
    HasDerivAt (fun s : ℝ => X (z s)) (X dz) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [X] using (hasDerivAt_const t (0 : ℂ))
  · simpa [X] using hz
  · change HasDerivAt (-(fun s : ℝ => star (z s))) (-star dz) t
    exact hz.star.neg
  · simpa [X] using (hasDerivAt_const t (0 : ℂ))

/-- The elementwise matrix norm of `X(z)` has exactly unit coefficient. -/
@[simp] theorem norm_X (z : ℂ) : ‖X z‖ = ‖z‖ := by
  apply le_antisymm
  · apply (Matrix.norm_le_iff (norm_nonneg z)).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> simp [X]
  · simpa [X] using (Matrix.norm_entry_le_entrywise_sup_norm (X z) (i := 0) (j := 1))

/-- The connection matrix itself is an actual element of the SU(2) Lie algebra. -/
def angularConnection (ω : ℝ) : su2 := ⟨ω • H, su2.smul_mem ω H_mem_su2⟩

/-- This is covariant differentiation by the actual matrix connection `ωH`. -/
theorem angularCovariantDerivative_eq_connection (ω : ℝ) (A dA : Matrix2) :
    angularCovariantDerivative ω A dA = dA + ⁅(angularConnection ω : Matrix2), A⁆ := by
  change dA + ω • ⁅H, A⁆ = dA + ⁅ω • H, A⁆
  rw [smul_lie]

/-- The offdiagonal embedding is continuous as a map of actual matrices. -/
theorem continuous_X : Continuous X := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j
  · simpa [X] using (continuous_const : Continuous (fun _ : ℂ => (0 : ℂ)))
  · change Continuous (fun z : ℂ => z)
    exact continuous_id
  · change Continuous (fun z : ℂ => -star z)
    exact continuous_star.neg
  · simpa [X] using (continuous_const : Continuous (fun _ : ℂ => (0 : ℂ)))

section Circle

variable (T : ℝ)

/-- The actual offdiagonal matrix-valued circle map. -/
def offdiagCircle (z : C(AddCircle T, ℂ)) : C(AddCircle T, Matrix2) :=
  ⟨fun t => X (z t), continuous_X.comp z.continuous⟩

@[simp] theorem offdiagCircle_apply (z : C(AddCircle T, ℂ)) (t : AddCircle T) :
    offdiagCircle T z t = X (z t) := rfl

/-- The actual upper-right component of a continuous matrix-valued map. -/
def upperRightComponent (A : C(AddCircle T, Matrix2)) : C(AddCircle T, ℂ) :=
  ⟨fun t => A t 0 1,
    (continuous_apply 1).comp ((continuous_apply 0).comp A.continuous)⟩

@[simp] theorem upperRightComponent_offdiagCircle (z : C(AddCircle T, ℂ)) :
    upperRightComponent T (offdiagCircle T z) = z := rfl

/-- The explicitly chosen upper-right component L² norm, with Haar measure.
This is a component seminorm on all matrices and a norm on the offdiagonal subspace. -/
def upperRightL2Norm [Fact (0 < T)] (A : C(AddCircle T, Matrix2)) : ℝ :=
  ‖toCircleL2 T (upperRightComponent T A)‖

@[simp] theorem upperRightL2Norm_offdiagCircle [Fact (0 < T)] (z : C(AddCircle T, ℂ)) :
    upperRightL2Norm T (offdiagCircle T z) = ‖toCircleL2 T z‖ := rfl

/-- The actual continuous circle matrix connection applied to a value and derivative map. -/
def angularCircleDerivative (ω : ℝ) (A dA : C(AddCircle T, Matrix2)) :
    C(AddCircle T, Matrix2) :=
  dA + ω • (ContinuousMap.const (AddCircle T) H * A -
    A * ContinuousMap.const (AddCircle T) H)

@[simp] theorem angularCircleDerivative_apply (ω : ℝ)
    (A dA : C(AddCircle T, Matrix2)) (t : AddCircle T) :
    angularCircleDerivative T ω A dA t = angularCovariantDerivative ω (A t) (dA t) := rfl

/-- The actual circle matrix connection equals the scalar shift `2ω`, pointwise as matrices. -/
theorem angularCircleDerivative_offdiagCircle (ω : ℝ) (z dz : C(AddCircle T, ℂ)) :
    angularCircleDerivative T ω (offdiagCircle T z) (offdiagCircle T dz) =
      offdiagCircle T (dz + (Complex.I * ((2 * ω : ℝ) : ℂ)) • z) := by
  apply ContinuousMap.ext
  intro t
  exact angularCovariantDerivative_X ω (z t) (dz t)

/-- A scalar C¹ circle map differentiates to the actual stated matrix derivative. -/
theorem circle_hasDerivAt_offdiagCircle (z dz : C(AddCircle T, ℂ))
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => z (s : AddCircle T))
      (dz (t : AddCircle T)) t) (t : ℝ) :
    HasDerivAt (fun s : ℝ => offdiagCircle T z (s : AddCircle T))
      (offdiagCircle T dz (t : AddCircle T)) t :=
  hasDerivAt_X (hderiv t)

/-- The actual derivative, computed by Mathlib `deriv`, obeys the matrix connection formula. -/
theorem circle_covariant_deriv_X (ω : ℝ) (z dz : C(AddCircle T, ℂ))
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => z (s : AddCircle T))
      (dz (t : AddCircle T)) t) (t : ℝ) :
    angularCovariantDerivative ω (offdiagCircle T z (t : AddCircle T))
      (deriv (fun s : ℝ => offdiagCircle T z (s : AddCircle T)) t) =
      X (dz (t : AddCircle T) + Complex.I * ((2 * ω : ℝ) : ℂ) * z (t : AddCircle T)) := by
  have hd := (circle_hasDerivAt_offdiagCircle T z dz hderiv t).deriv
  exact (congrArg (angularCovariantDerivative ω (offdiagCircle T z (t : AddCircle T))) hd).trans
    (angularCovariantDerivative_X ω _ _)

end Circle

/-- The actual offdiagonal SU(2) angular connection satisfies the scalar circle gap
for shift `2ω` in a compact subinterval of `(0,1)`. -/
theorem circleC1_connection_lower_bound [Fact (0 < 2 * Real.pi)]
    {a b ω : ℝ} (ha : 0 < a) (hb : b < 1) (hω : 2 * ω ∈ Set.Icc a b)
    (z dz : C(AddCircle (2 * Real.pi), ℂ))
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => z (s : AddCircle (2 * Real.pi)))
      (dz (t : AddCircle (2 * Real.pi))) t) :
    intervalGap a b * upperRightL2Norm (2 * Real.pi) (offdiagCircle (2 * Real.pi) z) ≤
      upperRightL2Norm (2 * Real.pi)
        (angularCircleDerivative (2 * Real.pi) ω
          (offdiagCircle (2 * Real.pi) z) (offdiagCircle (2 * Real.pi) dz)) := by
  rw [angularCircleDerivative_offdiagCircle]
  exact circleC1_raw_twisted_lower_bound ha hb hω z dz hderiv

/-- Equivalently, a compact holonomy interval in `(0,1/2)` has gap `min(2a,1-2b)`. -/
theorem circleC1_holonomy_interval_lower_bound [Fact (0 < 2 * Real.pi)]
    {a b ω : ℝ} (ha : 0 < a) (hb : b < 1 / 2) (hω : ω ∈ Set.Icc a b)
    (z dz : C(AddCircle (2 * Real.pi), ℂ))
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => z (s : AddCircle (2 * Real.pi)))
      (dz (t : AddCircle (2 * Real.pi))) t) :
    intervalGap (2 * a) (2 * b) *
      upperRightL2Norm (2 * Real.pi) (offdiagCircle (2 * Real.pi) z) ≤
      upperRightL2Norm (2 * Real.pi)
        (angularCircleDerivative (2 * Real.pi) ω
          (offdiagCircle (2 * Real.pi) z) (offdiagCircle (2 * Real.pi) dz)) := by
  apply circleC1_connection_lower_bound (by linarith) (by linarith) _ z dz hderiv
  exact ⟨by linarith [hω.1], by linarith [hω.2]⟩

end KnotHolonomy.Analysis.SU2AngularConnection



