import KnotHolonomy.Dots.Development.SingularAnalysis.SU2Coordinates
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# A tagged invariant real Hilbert model of the actual su(2)

The existing actual subtype keeps its Elementwise/max norm. This separate L2-product
copy has its inherited real Hilbert structure. The equivalence, both norm constants,
and the literal normalized trace pairing are proved explicitly. No complex scalar
structure is imposed on the real Lie algebra, and the raw CS trace is unchanged.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Analysis.SU2AngularConnection

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

attribute [local instance] LieRing.ofAssociativeRing
local instance hilberttraceModule : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

/-- A separately tagged real Hilbert space, not a new norm instance on actual su(2). -/
abbrev HilbertSU2 := WithLp 2 (ℝ × ℂ)

/-- Explicit norm-equivalence to the original max-norm real Lie algebra. -/
def toActual : HilbertSU2 ≃L[ℝ] su2 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℂ).trans
    SU2Coordinates.coordinateIsometry.toContinuousLinearEquiv

/-- Literal inclusion of the Hilbert coordinates into the actual matrices. -/
def toMatrix : HilbertSU2 →L[ℝ] Matrix2 :=
  SU2Coordinates.inclusion.comp toActual.toContinuousLinearMap

@[simp] theorem toMatrix_apply (p : HilbertSU2) :
    toMatrix p = coordinateMatrix (WithLp.ofLp p) := rfl

@[simp] theorem toActual_coe (p : HilbertSU2) :
    (toActual p : Matrix2) = toMatrix p := rfl

@[simp] theorem norm_toMatrix (p : HilbertSU2) : ‖toMatrix p‖ = ‖toActual p‖ := rfl

theorem norm_toActual_eq_max (p : HilbertSU2) :
    ‖toActual p‖ = max ‖p.fst‖ ‖p.snd‖ := by
  change ‖SU2Coordinates.coordinateIsometry (WithLp.ofLp p)‖ = _
  rw [SU2Coordinates.coordinateIsometry.norm_map]
  rfl

/-- The lower comparison has constant one on the physical real Lie algebra. -/
theorem norm_toActual_le (p : HilbertSU2) : ‖toActual p‖ ≤ ‖p‖ := by
  rw [norm_toActual_eq_max]
  exact max_le (WithLp.norm_fst_le ℝ p) (WithLp.norm_snd_le ℝ p)

/-- The upper comparison has constant sqrt(2), with no reciprocal ambiguity. -/
theorem norm_le_sqrt_two_mul_actual (p : HilbertSU2) :
    ‖p‖ ≤ Real.sqrt 2 * ‖toActual p‖ := by
  have hf : ‖p.fst‖ ≤ ‖toActual p‖ := by rw [norm_toActual_eq_max]; exact le_max_left _ _
  have hs : ‖p.snd‖ ≤ ‖toActual p‖ := by rw [norm_toActual_eq_max]; exact le_max_right _ _
  have hf2 := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.2 hf
  have hs2 := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.2 hs
  have hn := WithLp.prod_norm_sq_eq_of_L2 p
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : 0 ≤ Real.sqrt 2 * ‖toActual p‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith [sq_nonneg (‖p‖ - Real.sqrt 2 * ‖toActual p‖)]

/-- Literal matrix trace, including its realness and the exact factor two. -/
theorem trace_product (p q : HilbertSU2) :
    Matrix.trace (toMatrix p * toMatrix q) = (-2 : ℂ) * (⟪p, q⟫_ℝ : ℂ) := by
  apply Complex.ext <;>
    simp [toMatrix_apply, coordinateMatrix, Matrix.trace, Fin.sum_univ_two,
      WithLp.prod_inner_apply, Complex.inner, Complex.mul_re, Complex.mul_im] <;> ring

/-- The Hilbert pairing is exactly the invariant normalized negative real trace. -/
theorem inner_eq_neg_half_trace (p q : HilbertSU2) :
    ⟪p, q⟫_ℝ = -(1 / 2 : ℝ) * (Matrix.trace (toMatrix p * toMatrix q)).re := by
  rw [trace_product]
  simp

theorem trace_product_im (p q : HilbertSU2) :
    (Matrix.trace (toMatrix p * toMatrix q)).im = 0 := by
  rw [trace_product]
  simp

/-- Raw trace energy remains twice the squared Hilbert norm. -/
theorem neg_trace_square_re (p : HilbertSU2) :
    -(Matrix.trace (toMatrix p * toMatrix p)).re = 2 * ‖p‖ ^ 2 := by
  have h := inner_eq_neg_half_trace p p
  rw [real_inner_self_eq_norm_sq] at h
  linarith

/-- Transporting back to Hilbert coordinates recovers the original actual matrix. -/
@[simp] theorem toMatrix_symm (A : su2) : toMatrix (toActual.symm A) = (A : Matrix2) := by
  change ((toActual (toActual.symm A) : su2) : Matrix2) = _
  rw [toActual.apply_symm_apply]

/-- The normalized trace pairing on the unchanged actual real Lie algebra. -/
theorem actual_inner_trace (A B : su2) :
    ⟪toActual.symm A, toActual.symm B⟫_ℝ =
      -(1 / 2 : ℝ) * (Matrix.trace ((A : Matrix2) * (B : Matrix2))).re := by
  rw [inner_eq_neg_half_trace, toMatrix_symm, toMatrix_symm]

/-- Exact infinitesimal invariance: the actual Lie bracket is skew for this Hilbert pairing. -/
theorem actual_bracket_skew (A B C : su2) :
    ⟪toActual.symm ⁅A, B⁆, toActual.symm C⟫_ℝ +
      ⟪toActual.symm B, toActual.symm ⁅A, C⁆⟫_ℝ = 0 := by
  rw [actual_inner_trace, actual_inner_trace]
  change -(1 / 2 : ℝ) * (Matrix.trace
    (((A : Matrix2) * (B : Matrix2) - (B : Matrix2) * (A : Matrix2)) * (C : Matrix2))).re +
      -(1 / 2 : ℝ) * (Matrix.trace
        ((B : Matrix2) * ((A : Matrix2) * (C : Matrix2) - (C : Matrix2) * (A : Matrix2)))).re = 0
  simp only [sub_mul, mul_sub, Matrix.trace_sub, Complex.sub_re]
  have ht := congrArg Complex.re (Matrix.trace_mul_cycle (A : Matrix2) (B : Matrix2) (C : Matrix2))
  have ht' := congrArg Complex.re (Matrix.trace_mul_cycle (B : Matrix2) (C : Matrix2) (A : Matrix2))
  simp only [mul_assoc] at ht ht'
  simp only [mul_assoc]
  linarith

/-- A genuine bounded infinitesimal adjoint operator on the separately tagged Hilbert space. -/
def adjoint (A : su2) : HilbertSU2 →L[ℝ] HilbertSU2 :=
  toActual.symm.toContinuousLinearMap.comp
    ((LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ su2 A)).comp toActual.toContinuousLinearMap)

@[simp] theorem adjoint_apply (A : su2) (p : HilbertSU2) :
    adjoint A p = toActual.symm ⁅A, toActual p⁆ := rfl

/-- Literal matrix commutator bridge for the bounded Hilbert adjoint action. -/
@[simp] theorem toMatrix_adjoint (A : su2) (p : HilbertSU2) :
    toMatrix (adjoint A p) = (A : Matrix2) * toMatrix p - toMatrix p * A := by
  rw [adjoint_apply, toMatrix_symm]
  rfl

/-- Pointwise algebraic skew-adjointness, not an assertion about differential adjoint domains. -/
theorem adjoint_inner_skew (A : su2) (p q : HilbertSU2) :
    ⟪adjoint A p, q⟫_ℝ = -⟪p, adjoint A q⟫_ℝ := by
  have h := actual_bracket_skew A (toActual p) (toActual q)
  simpa only [toActual.symm_apply_apply, ← adjoint_apply, eq_neg_iff_add_eq_zero] using h

/-- The genuine bounded Hilbert-space adjoint of the pointwise Lie action. -/
theorem adjoint_adjoint_eq_neg (A : su2) :
    ContinuousLinearMap.adjoint (adjoint A) = -adjoint A := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro p q
  simp only [neg_apply, inner_neg_left, adjoint_inner_skew, neg_neg]

/-- The unchanged diagonal real generator in Hilbert coordinates. -/
def diagonal (a : ℝ) : HilbertSU2 := WithLp.toLp 2 (a, 0)

/-- The unchanged complex root plane, viewed as a real Hilbert summand. -/
def root (z : ℂ) : HilbertSU2 := WithLp.toLp 2 (0, z)

@[simp] theorem toMatrix_diagonal (a : ℝ) : toMatrix (diagonal a) = a • H := by
  change coordinateMatrix (a, 0) = _
  rw [coordinateMatrix_eq]
  have h : X (0 : ℂ) = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  rw [h, add_zero]

@[simp] theorem toMatrix_root (z : ℂ) : toMatrix (root z) = X z := by
  change coordinateMatrix (0, z) = _
  simp [coordinateMatrix_eq]

@[simp] theorem norm_diagonal (a : ℝ) : ‖diagonal a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [diagonal]

@[simp] theorem norm_root (z : ℂ) : ‖root z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [root]

@[simp] theorem diagonal_root_orthogonal (a : ℝ) (z : ℂ) :
    ⟪diagonal a, root z⟫_ℝ = 0 := by
  simp [WithLp.prod_inner_apply, diagonal, root]

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
