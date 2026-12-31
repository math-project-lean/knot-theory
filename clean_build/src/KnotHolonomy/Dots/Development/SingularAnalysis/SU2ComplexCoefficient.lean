import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Explicit complex Hilbert coefficients and their actual matrix realization

The complex coefficient space is C^3 with its Euclidean norm. It is not the real
su(2) subtype with an invalid complex scalar structure. Literal matrix coordinates
and the Hermitian trace identity fix its normalization. The physical real copy is
embedded separately and its matrix bridge is proved below.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Analysis.SU2AngularConnection

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2ComplexCoefficient
open SU2HilbertTrace

/-- The complex Hilbert coefficient space with three colour components. -/
abbrev Color := EuclideanSpace ℂ (Fin 3)

/-- Literal a H + b X(1) + c X(i), extended complex-linearly. -/
def matrix (z : Color) : Matrix2 :=
  !![Complex.I * z 0, z 1 + Complex.I * z 2;
    -z 1 + Complex.I * z 2, -Complex.I * z 0]

def matrixLinear : Color →ₗ[ℂ] Matrix2 where
  toFun := matrix
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrix] <;> ring
  map_smul' c z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrix, mul_add] <;> ring

/-- Bounded map into the unchanged Elementwise matrix norm. -/
def matrixCLM : Color →L[ℂ] Matrix2 := matrixLinear.toContinuousLinearMap

@[simp] theorem matrixCLM_apply (z : Color) : matrixCLM z = matrix z := rfl

@[simp] theorem trace_matrix (z : Color) : Matrix.trace (matrix z) = 0 := by
  simp [matrix, Matrix.trace, Fin.sum_univ_two]

/-- The complex inner product has its genuine Hermitian trace normalization. -/
theorem hermitian_trace (z w : Color) :
    Matrix.trace ((matrix z)ᴴ * matrix w) = 2 * ⟪z, w⟫_ℂ := by
  simp [matrix, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
    PiLp.inner_apply, Fin.sum_univ_succ]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem inner_eq_half_hermitian_trace (z w : Color) :
    ⟪z, w⟫_ℂ = (1 / 2 : ℂ) * Matrix.trace ((matrix z)ᴴ * matrix w) := by
  rw [hermitian_trace]
  ring

theorem hermitian_trace_self_re (z : Color) :
    (Matrix.trace ((matrix z)ᴴ * matrix z)).re = 2 * ‖z‖ ^ 2 := by
  rw [hermitian_trace]
  have hn := norm_sq_eq_re_inner (𝕜 := ℂ) z
  simpa using congrArg (fun r : ℝ => 2 * r) hn.symm

theorem hermitian_trace_self_im (z : Color) :
    (Matrix.trace ((matrix z)ᴴ * matrix z)).im = 0 := by
  rw [hermitian_trace]
  simp [← Complex.ofReal_pow]

/-- Literal coordinate recovery, hence no kernel is introduced by matrix realization. -/
theorem matrix_injective : Function.Injective matrix := by
  intro z w h
  have h00 := congrArg (fun M : Matrix2 => M 0 0) h
  have h01 := congrArg (fun M : Matrix2 => M 0 1) h
  have h10 := congrArg (fun M : Matrix2 => M 1 0) h
  simp [matrix] at h00 h01 h10
  ext j
  fin_cases j
  · exact h00
  · change z 1 = w 1
    linear_combination (h01 - h10) / 2
  · have hc : Complex.I * z 2 = Complex.I * w 2 := by
      linear_combination (h01 + h10) / 2
    exact mul_left_cancel₀ Complex.I_ne_zero hc

/-- Coordinatewise conjugation is the physical reality involution. -/
def realConjugate (z : Color) : Color := WithLp.toLp 2 (fun j => star (z j))

@[simp] theorem realConjugate_apply (z : Color) (j : Fin 3) :
    realConjugate z j = star (z j) := rfl

@[simp] theorem realConjugate_involutive (z : Color) : realConjugate (realConjugate z) = z := by
  ext j
  simp [realConjugate_apply]

/-- The conjugation involution corresponds to negative matrix Hermitian transpose. -/
theorem matrix_realConjugate (z : Color) : matrix (realConjugate z) = -(matrix z)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, realConjugate_apply, Matrix.conjTranspose] <;> ring

/-- Physical reality is exactly the literal skew-Hermitian condition. -/
theorem realConjugate_eq_iff_skew (z : Color) :
    realConjugate z = z ↔ (matrix z)ᴴ = -matrix z := by
  constructor
  · intro h
    have hm := matrix_realConjugate z
    rw [h] at hm
    simpa only [neg_neg] using congrArg Neg.neg hm.symm
  · intro h
    apply matrix_injective
    rw [matrix_realConjugate, h, neg_neg]

/-- Physical reality is exactly membership in the existing real Lie algebra. -/
theorem realConjugate_eq_iff_mem_su2 (z : Color) :
    realConjugate z = z ↔ matrix z ∈ su2 := by
  rw [realConjugate_eq_iff_skew]
  constructor
  · intro h
    exact ⟨h, trace_matrix z⟩
  · intro h
    exact h.1

/-- The actual real Hilbert su(2) coordinates embedded into the complexification. -/
def realEmbed (p : HilbertSU2) : Color :=
  WithLp.toLp 2 ![(p.fst : ℂ), (p.snd.re : ℂ), (p.snd.im : ℂ)]

@[simp] theorem matrix_realEmbed (p : HilbertSU2) : matrix (realEmbed p) = toMatrix p := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matrix, realEmbed, toMatrix_apply, coordinateMatrix]

theorem realEmbed_inner (p q : HilbertSU2) :
    ⟪realEmbed p, realEmbed q⟫_ℂ = (⟪p, q⟫_ℝ : ℂ) := by
  apply Complex.ext <;>
    simp [PiLp.inner_apply, Fin.sum_univ_succ, realEmbed, WithLp.prod_inner_apply,
      Complex.inner, Complex.mul_re, Complex.mul_im]

theorem realEmbed_norm (p : HilbertSU2) : ‖realEmbed p‖ = ‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖realEmbed p‖ ^ 2 = (⟪realEmbed p, realEmbed p⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = ‖p‖ ^ 2 := by rw [realEmbed_inner, Complex.ofReal_re, real_inner_self_eq_norm_sq]

/-- Genuine real-linear Hilbert isometry into the complex coefficient space. -/
def realEmbedding : HilbertSU2 →ₗᵢ[ℝ] Color where
  toLinearMap := {
    toFun := realEmbed
    map_add' := by intros; ext j; fin_cases j <;> simp [realEmbed]
    map_smul' := by intros; ext j; fin_cases j <;> simp [realEmbed, Complex.real_smul] }
  norm_map' := realEmbed_norm

@[simp] theorem realEmbedding_apply (p : HilbertSU2) : realEmbedding p = realEmbed p := rfl

@[simp] theorem realConjugate_realEmbed (p : HilbertSU2) :
    realConjugate (realEmbed p) = realEmbed p := by
  ext j
  fin_cases j <;> simp [realConjugate_apply, realEmbed]

/-- Explicit inverse coordinates on all trace-free complex matrices. -/
def recover (A : Matrix2) : Color :=
  WithLp.toLp 2 ![-Complex.I * A 0 0, (A 0 1 - A 1 0) / 2,
    -Complex.I * (A 0 1 + A 1 0) / 2]

@[simp] theorem recover_matrix (z : Color) : recover (matrix z) = z := by
  ext j
  fin_cases j <;> apply Complex.ext <;>
    simp [recover, matrix, Complex.mul_re, Complex.mul_im] <;> ring

theorem matrix_recover (A : Matrix2) (hA : Matrix.trace A = 0) : matrix (recover A) = A := by
  have ht : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hA
  have hr : (A 0 0).re + (A 1 1).re = 0 := by simpa using congrArg Complex.re ht
  have hi : (A 0 0).im + (A 1 1).im = 0 := by simpa using congrArg Complex.im ht
  ext i j
  fin_cases i <;> fin_cases j
  all_goals apply Complex.ext
  all_goals simp [matrix, recover, Complex.mul_re, Complex.mul_im]
  all_goals first | (solve | ring) | linarith

/-- The complex realization has exactly the full traceless matrix range. -/
theorem mem_range_matrix_iff (A : Matrix2) :
    A ∈ Set.range matrix ↔ Matrix.trace A = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    exact trace_matrix z
  · intro h
    exact ⟨recover A, matrix_recover A h⟩

/-- Every physical real vector is the embedded original Hilbert su(2) vector. -/
theorem mem_range_realEmbed_iff (z : Color) :
    z ∈ Set.range realEmbed ↔ realConjugate z = z := by
  constructor
  · rintro ⟨p, rfl⟩
    exact realConjugate_realEmbed p
  · intro h
    let A : su2 := ⟨matrix z, (realConjugate_eq_iff_mem_su2 z).mp h⟩
    refine ⟨toActual.symm A, ?_⟩
    apply matrix_injective
    rw [matrix_realEmbed, toMatrix_symm]

/-- Coordinate conjugation is a real-linear isometric involution. -/
def conjugation : Color ≃ₗᵢ[ℝ] Color where
  toLinearEquiv := {
    toFun := realConjugate
    invFun := realConjugate
    left_inv := realConjugate_involutive
    right_inv := realConjugate_involutive
    map_add' := by intros; ext j; simp [realConjugate_apply]
    map_smul' := by intros; ext j; simp [realConjugate_apply, Complex.real_smul] }
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq, realConjugate_apply]

@[simp] theorem conjugation_apply (z : Color) : conjugation z = realConjugate z := rfl

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2ComplexCoefficient
