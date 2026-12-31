import KnotHolonomy.Dots.SharedGeometry
import KnotHolonomy.Dots.Development.ReferenceConnection.SourceForm
import KnotHolonomy.Analysis.SU2BoundaryAngular

/-!
# The actual singular reference on punctured Euclidean four-space

Coordinates are (t,s,x,y), with the genuine Euclidean metric. The normal complex
coordinate uses the existing tube-source orthonormal coordinate map. The angular
one-form is literally Im(z⁻¹ dz); its unit angular value is 1/r. No curved-tube
isometry, volume identity, L4 perturbation hypothesis or boundary domain is used.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped Matrix Matrix.Norms.Elementwise
open Set

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SingularReference
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryAngular

attribute [local instance] LieRing.ofAssociativeRing

/-- Projection onto the actual third and fourth Euclidean coordinates. -/
def normalProjection : E4 →L[ℝ] E2 := LinearMap.toContinuousLinearMap {
  toFun p := WithLp.toLp 2 ![p 2, p 3]
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' c p := by ext i; fin_cases i <;> rfl }

@[simp] theorem normalProjection_apply (p : E4) :
    normalProjection p = WithLp.toLp 2 ![p 2, p 3] := rfl

/-- The same complex normal coordinate as the actual source normal form. -/
def normalCoordinate : E4 →L[ℝ] ℂ := normalComplexCLM.comp normalProjection

@[simp] theorem normalCoordinate_apply (p : E4) :
    normalCoordinate p = (p 2 : ℂ) + (p 3 : ℂ) * Complex.I := by
  change Complex.orthonormalBasisOneI.repr.symm (normalProjection p) = _
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  rfl

theorem normalCoordinate_norm (p : E4) : ‖normalCoordinate p‖ = ‖normalProjection p‖ :=
  Complex.orthonormalBasisOneI.repr.symm.norm_map _

theorem normalProjection_norm_le (p : E4) : ‖normalProjection p‖ ≤ ‖p‖ := by
  have h2 : ‖normalProjection p‖ ^ 2 = p 2 ^ 2 + p 3 ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  have h4 := EuclideanSpace.real_norm_sq_eq p
  simp [Fin.sum_univ_succ] at h4
  nlinarith [norm_nonneg (normalProjection p), norm_nonneg p, sq_nonneg (p 0), sq_nonneg (p 1)]

theorem normalCoordinate_norm_le (p : E4) : ‖normalCoordinate p‖ ≤ ‖p‖ := by
  rw [normalCoordinate_norm]
  exact normalProjection_norm_le p

/-- Actual Euclidean normal radius, not an independent positive parameter. -/
def radius (p : E4) : ℝ := ‖normalCoordinate p‖

def punctured : Set E4 := {p | normalCoordinate p ≠ 0}

theorem punctured_isOpen : IsOpen punctured :=
  isOpen_ne_fun normalCoordinate.continuous continuous_const

theorem radius_pos {p : E4} (hp : p ∈ punctured) : 0 < radius p := norm_pos_iff.mpr hp

/-- Actual rotation tangent ∂θ=(0,0,-y,x), with length r. -/
def angularVector (p : E4) : E4 := WithLp.toLp 2 ![0, 0, -p 3, p 2]

@[simp] theorem normalCoordinate_angularVector (p : E4) :
    normalCoordinate (angularVector p) = normalCoordinate p * Complex.I := by
  apply Complex.ext <;> simp [normalCoordinate_apply, angularVector]

theorem angularVector_norm (p : E4) : ‖angularVector p‖ = radius p := by
  rw [radius, normalCoordinate_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, angularVector]
  ring

/-- The genuine normal component of an E4 point. -/
def normalVector (p : E4) : E4 := WithLp.toLp 2 ![0, 0, p 2, p 3]

/-- Actual rotation curve through p; its tangent is verified at zero. -/
def rotationCurve (p : E4) (theta : ℝ) : E4 :=
  (p - normalVector p) + Real.cos theta • normalVector p + Real.sin theta • angularVector p

@[simp] theorem rotationCurve_zero (p : E4) : rotationCurve p 0 = p := by
  simp [rotationCurve]

theorem rotationCurve_hasDerivAt_zero (p : E4) :
    HasDerivAt (rotationCurve p) (angularVector p) 0 := by
  have h := ((hasDerivAt_const 0 (p - normalVector p)).add
    ((Real.hasDerivAt_cos 0).smul_const (normalVector p))).add
      ((Real.hasDerivAt_sin 0).smul_const (angularVector p))
  convert h using 1
  · rfl
  · simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add]

/-- The orthonormal angular direction eθ=r⁻¹∂θ. -/
def angularUnit (p : E4) : E4 := (radius p)⁻¹ • angularVector p

theorem angularUnit_norm {p : E4} (hp : p ∈ punctured) : ‖angularUnit p‖ = 1 := by
  rw [angularUnit, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (radius_pos hp),
    angularVector_norm, inv_mul_cancel₀ (ne_of_gt (radius_pos hp))]

/-- The genuine one-form dθ, with the puncture kept out of its analytic domain. -/
def angularForm (p : E4) : E4 →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (normalCoordinate p)⁻¹).comp normalCoordinate)

@[simp] theorem angularForm_apply (p u : E4) :
    angularForm p u = ((normalCoordinate p)⁻¹ * normalCoordinate u).im := rfl

@[simp] theorem angularForm_angularVector {p : E4} (hp : p ∈ punctured) :
    angularForm p (angularVector p) = 1 := by
  rw [angularForm_apply, normalCoordinate_angularVector, ← mul_assoc,
    inv_mul_cancel₀ hp, one_mul, Complex.I_im]

theorem angularForm_angularUnit {p : E4} (hp : p ∈ punctured) :
    angularForm p (angularUnit p) = (radius p)⁻¹ := by
  rw [angularUnit, map_smul, angularForm_angularVector hp, smul_eq_mul, mul_one]

/-- Sharp actual Euclidean pointwise 1/r bound. -/
theorem angularForm_apply_bound (p u : E4) :
    ‖angularForm p u‖ ≤ (radius p)⁻¹ * ‖u‖ := by
  calc
    ‖angularForm p u‖ ≤ ‖(normalCoordinate p)⁻¹ * normalCoordinate u‖ := Complex.abs_im_le_norm _
    _ = (radius p)⁻¹ * ‖normalCoordinate u‖ := by rw [norm_mul, norm_inv]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (normalCoordinate_norm_le u) (inv_nonneg.mpr (norm_nonneg _))

/-- The singular coefficient has exactly the actual Euclidean norm 1/r. -/
theorem angularForm_norm {p : E4} (hp : p ∈ punctured) :
    ‖angularForm p‖ = (radius p)⁻¹ := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (norm_nonneg _))
      (angularForm_apply_bound p)
  · have h := (angularForm p).le_opNorm (angularUnit p)
    rw [angularForm_angularUnit hp, angularUnit_norm hp, mul_one, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (radius_pos hp))] at h
    exact h

/-- The literal uncut reference -ωH dθ on E4. It is part of the principal model. -/
def referenceForm (omega : ℝ) (p : E4) : E4 →L[ℝ] Matrix2 :=
  (angularForm p).smulRight (-omega • H)

@[simp] theorem referenceForm_apply (omega : ℝ) (p u : E4) :
    referenceForm omega p u = angularForm p u • (-omega • H) := rfl

theorem referenceForm_mem_su2 (omega : ℝ) (p u : E4) : referenceForm omega p u ∈ su2 :=
  su2.smul_mem _ (su2.smul_mem _ H_mem_su2)

theorem referenceForm_angularVector (omega : ℝ) {p : E4} (hp : p ∈ punctured) :
    referenceForm omega p (angularVector p) = -omega • H := by
  rw [referenceForm_apply, angularForm_angularVector hp, one_smul]

theorem referenceForm_angularUnit (omega : ℝ) {p : E4} (hp : p ∈ punctured) :
    referenceForm omega p (angularUnit p) = (radius p)⁻¹ • (-omega • H) := by
  rw [referenceForm_apply, angularForm_angularUnit hp]

/-- The inherited elementwise norm of the unchanged generator is one. -/
theorem generator_norm : ‖H‖ = 1 := by
  apply le_antisymm
  · apply (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> simp [H]
  · simpa [H] using (Matrix.norm_entry_le_entrywise_sup_norm H (i := 0) (j := 0))

/-- The actual singular coefficient norm is exactly |ω|/r on the punctured model. -/
theorem referenceForm_norm (omega : ℝ) {p : E4} (hp : p ∈ punctured) :
    ‖referenceForm omega p‖ = |omega| / radius p := by
  rw [referenceForm, ContinuousLinearMap.norm_smulRight_apply, angularForm_norm hp,
    norm_smul, generator_norm, Real.norm_eq_abs, abs_neg, mul_one]
  ring

/-- Actual angular adjoint expression, retaining arbitrary matrix value and derivative. -/
theorem reference_adjoint_angular (omega : ℝ) {p : E4} (hp : p ∈ punctured)
    (a da : Matrix2) :
    da + ⁅referenceForm omega p (angularVector p), a⁆ = boundaryMeridianDerivative omega a da := by
  rw [referenceForm_angularVector omega hp, boundaryMeridianDerivative]
  change da + ⁅(-omega) • H, a⁆ = da - omega • ⁅H, a⁆
  rw [smul_lie, neg_smul, sub_eq_add_neg]

/-- The actual off-diagonal root shift is -2ω, with no normalization change. -/
theorem reference_adjoint_angular_X (omega : ℝ) {p : E4} (hp : p ∈ punctured)
    (z dz : ℂ) :
    X dz + ⁅referenceForm omega p (angularVector p), X z⁆ =
      X (dz - Complex.I * ((2 * omega : ℝ) : ℂ) * z) := by
  rw [reference_adjoint_angular omega hp, boundaryMeridianDerivative_X]

/-- The diagonal constant stabilizer remains in the actual angular kernel. -/
theorem reference_adjoint_angular_diagonal (omega c : ℝ) (p : E4) :
    ⁅referenceForm omega p (angularVector p), c • H⁆ = 0 := by
  rw [referenceForm_apply, smul_lie, smul_lie, lie_smul, lie_self, smul_zero, smul_zero, smul_zero]

end KnotHolonomy.Dots.Development.SingularAnalysis.SingularReference
