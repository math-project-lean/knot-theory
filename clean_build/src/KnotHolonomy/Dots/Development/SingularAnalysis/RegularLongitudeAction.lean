import KnotHolonomy.Dots.Development.SingularAnalysis.RegularLongitudeCoefficient

/-! The literal physical zeroth-order longitude block of the regular Hessian,
with its sharp uniform coefficient estimate and true symmetric pairing. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open SU2HilbertTrace SU2OneForm SphereIntegration
open KnotHolonomy.Analysis.SU2AngularConnection

/-- The unchanged positive-div/curl row signs applied to the longitude color coefficient. -/
def regularLongitudeAction (c : ℝ) (u : RealForm) : RealForm := WithLp.toLp 2
  ![c • adjoint (angularConnection 1) (u 1),
    -(c • adjoint (angularConnection 1) (u 0)),
    -(c • adjoint (angularConnection 1) (u 3)),
    c • adjoint (angularConnection 1) (u 2)]

theorem regularLongitudeAction_add (c : ℝ) (u v : RealForm) :
    regularLongitudeAction c (u+v) = regularLongitudeAction c u + regularLongitudeAction c v := by
  ext j
  fin_cases j <;> simp [regularLongitudeAction,smul_add] <;> abel

theorem regularLongitudeAction_smul (c a : ℝ) (u : RealForm) :
    regularLongitudeAction c (a • u) = a • regularLongitudeAction c u := by
  ext j
  fin_cases j <;> simp [regularLongitudeAction,smul_smul] <;> module

theorem regularLongitudeAction_coefficient (c : ℝ) (u : RealForm) :
    regularLongitudeAction c u = c • regularLongitudeAction 1 u := by
  ext j
  fin_cases j <;> simp [regularLongitudeAction]

/-- The color generator norm bound uses the faithful trace Hilbert coefficient. -/
theorem regularLongitudeGenerator_norm_le : ‖adjoint (angularConnection 1)‖ ≤ 2 := by
  have he : toActual.symm (angularConnection 1) = diagonal 1 := by
    apply toActual.injective
    rw [toActual.apply_symm_apply]
    apply Subtype.ext
    exact (toMatrix_diagonal 1).symm
  simpa only [he,norm_diagonal,Real.norm_eq_abs,abs_one,mul_one] using norm_adjoint_le (angularConnection 1)

/-- A sharp enough physical bound with the literal factor-two SU2 root normalization. -/
theorem regularLongitudeAction_norm_le (c : ℝ) (u : RealForm) :
    ‖regularLongitudeAction c u‖ ≤ 2 * |c| * ‖u‖ := by
  have hb (j : Fin 4) : ‖adjoint (angularConnection 1) (u j)‖^2 ≤ 4*‖u j‖^2 := by
    have h := (adjoint (angularConnection 1)).le_opNorm (u j)
    have hh : ‖adjoint (angularConnection 1) (u j)‖ ≤ 2*‖u j‖ :=
      h.trans (mul_le_mul_of_nonneg_right regularLongitudeGenerator_norm_le (norm_nonneg _))
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*‖u j‖)).mpr hh
    nlinarith only [hs]
  have hu : ‖u‖^2 = ‖u 0‖^2+‖u 1‖^2+‖u 2‖^2+‖u 3‖^2 := by
    simp [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_four]
  have he : ‖regularLongitudeAction c u‖^2 = c^2 *
      (‖adjoint (angularConnection 1) (u 0)‖^2+‖adjoint (angularConnection 1) (u 1)‖^2+
       ‖adjoint (angularConnection 1) (u 2)‖^2+‖adjoint (angularConnection 1) (u 3)‖^2) := by
    simp [regularLongitudeAction,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_four,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * |c| * ‖u‖)).mp
  rw [he,mul_pow,mul_pow,sq_abs,hu]
  have hs := add_le_add (add_le_add (hb 0) (hb 1)) (add_le_add (hb 2) (hb 3))
  nlinarith only [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hs)]

/-- Literal real-linear physical action, with its actual finite-dimensional bound. -/
def regularLongitudeActionCLM (c : ℝ) : RealForm →L[ℝ] RealForm :=
  ({toFun := regularLongitudeAction c, map_add' := regularLongitudeAction_add c,
    map_smul' := regularLongitudeAction_smul c} : RealForm →ₗ[ℝ] RealForm).mkContinuous
    (2*|c|) (regularLongitudeAction_norm_le c)

@[simp] theorem regularLongitudeActionCLM_apply (c : ℝ) (u : RealForm) :
    regularLongitudeActionCLM c u = regularLongitudeAction c u := rfl

/-- The product of the commuting skew color and form actions has the genuine
symmetric physical pairing required to move the bounded term to the output. -/
theorem regularLongitudeAction_inner (c : ℝ) (u v : RealForm) :
    ⟪regularLongitudeAction c u,v⟫_ℝ = ⟪u,regularLongitudeAction c v⟫_ℝ := by
  simp only [PiLp.inner_apply,Fin.sum_univ_four]
  change (⟪c • adjoint (angularConnection 1) (u 1),v 0⟫_ℝ +
    ⟪-(c • adjoint (angularConnection 1) (u 0)),v 1⟫_ℝ +
    ⟪-(c • adjoint (angularConnection 1) (u 3)),v 2⟫_ℝ +
    ⟪c • adjoint (angularConnection 1) (u 2),v 3⟫_ℝ) =
    (⟪u 0,c • adjoint (angularConnection 1) (v 1)⟫_ℝ +
    ⟪u 1,-(c • adjoint (angularConnection 1) (v 0))⟫_ℝ +
    ⟪u 2,-(c • adjoint (angularConnection 1) (v 3))⟫_ℝ +
    ⟪u 3,c • adjoint (angularConnection 1) (v 2)⟫_ℝ)
  simp only [real_inner_smul_left,real_inner_smul_right,inner_neg_left,inner_neg_right,adjoint_inner_skew]
  ring

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
