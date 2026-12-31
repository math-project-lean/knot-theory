import KnotHolonomy.Dots.Development.FixedConeBridge.NativeSpatialMultiplier

/-!
# Exact root-only norm of the actual angular connection block

The angular coefficient occupies the fourth physical row, in the ordering
`(scalar, longitude, radial, angular)`.  The literal native spatial connection
block annihilates the diagonal colour summand, and its invariant Hilbert norm
is exactly twice the absolute coefficient times the root projection norm.
No diagonal-over-radius estimate is assumed or required by this algebraic fact.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped Matrix InnerProductSpace

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open SingularAnalysis SU2OneForm SU2HilbertTrace

/-- Root projection in the current invariant Hilbert carrier, in all four rows. -/
def nativeRootProjection (u : RealForm) : RealForm :=
  WithLp.toLp 2 (fun j => root ((u j).snd))

@[simp] theorem nativeRootProjection_apply (u : RealForm) (j : Fin 4) :
    nativeRootProjection u j = root ((u j).snd) := rfl

theorem nativeRootProjection_norm_sq (u : RealForm) :
    ‖nativeRootProjection u‖ ^ 2 = ∑ j : Fin 4, ‖(u j).snd‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [nativeRootProjection_apply, norm_root]

/-- A purely diagonal coefficient in the physical angular row. -/
def nativeAngularCoefficient (c : ℝ) : RealForm :=
  WithLp.toLp 2 ![0, 0, 0, diagonal c]

/-- Literal matrix commutator, with the actual factor-two normalization. -/
theorem native_diagonal_bracket_coordinates (c : ℝ) (X : HilbertSU2) :
    SU2HolderBracket.bracket (diagonal c) X =
      root ((2 : ℂ) * Complex.I * ((c : ℂ) * X.snd)) := by
  rw [SU2HolderBracket.bracket_apply, adjoint_eq_bracketCoordinates]
  simp [bracketCoordinates, diagonal, root]

theorem native_diagonal_bracket_norm (c : ℝ) (X : HilbertSU2) :
    ‖SU2HolderBracket.bracket (diagonal c) X‖ = 2 * |c| * ‖X.snd‖ := by
  rw [native_diagonal_bracket_coordinates, norm_root]
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  norm_num
  ring

/-- The four literal rows after the native first-row sign convention. -/
theorem spatialConnectionBlock_angular_rows (c : ℝ) (u : RealForm) :
    spatialConnectionBlock (nativeAngularCoefficient c) u =
      WithLp.toLp 2 ![SU2HolderBracket.bracket (diagonal c) (u 3),
        -SU2HolderBracket.bracket (diagonal c) (u 2),
        SU2HolderBracket.bracket (diagonal c) (u 1),
        -SU2HolderBracket.bracket (diagonal c) (u 0)] := by
  apply PiLp.ext
  intro j
  fin_cases j <;>
    simp [spatialConnectionBlock, nativeAngularCoefficient, connectionBlock,
      -SU2HolderBracket.bracket_apply]

/-- The genuine block ignores every diagonal colour component of the field. -/
theorem spatialConnectionBlock_angular_root_only (c : ℝ) (u : RealForm) :
    spatialConnectionBlock (nativeAngularCoefficient c) u =
      spatialConnectionBlock (nativeAngularCoefficient c) (nativeRootProjection u) := by
  rw [spatialConnectionBlock_angular_rows, spatialConnectionBlock_angular_rows]
  apply PiLp.ext
  intro j
  fin_cases j <;>
    simp [native_diagonal_bracket_coordinates, nativeRootProjection, root,
      -SU2HolderBracket.bracket_apply]

/-- Sharp identity in the actual Hilbert form norm, not an abstract operator norm. -/
theorem spatialConnectionBlock_angular_norm (c : ℝ) (u : RealForm) :
    ‖spatialConnectionBlock (nativeAngularCoefficient c) u‖ =
      2 * |c| * ‖nativeRootProjection u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [spatialConnectionBlock_angular_rows, PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, norm_neg,
    native_diagonal_bracket_norm, mul_pow, nativeRootProjection_norm_sq]
  ring

/-- The weaker factor-four bound is available for callers using that normalization. -/
theorem spatialConnectionBlock_angular_norm_le_four (c : ℝ) (u : RealForm) :
    ‖spatialConnectionBlock (nativeAngularCoefficient c) u‖ ≤
      4 * |c| * ‖nativeRootProjection u‖ := by
  rw [spatialConnectionBlock_angular_norm]
  nlinarith [mul_nonneg (abs_nonneg c) (norm_nonneg (nativeRootProjection u))]

end KnotHolonomy.Dots.Development.FixedConeBridge
