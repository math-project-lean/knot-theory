import KnotHolonomy.Dots.Development.SingularAnalysis.SingularReferenceCurvature
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2ConnectionNativeCore

/-!
# The actual Cartesian four-dimensional singular Coulomb-ASD smooth core

The coefficient is the constructed actual -omega H dtheta, with 1/r retained
inside the principal model. The fields being differentiated are genuine real
Hilbert-su2 Schwartz one-forms. The existing native adjoint covariant derivative
and the literal normalized four rows are identified without any L4 assumption
on the singular coefficient. This is a smooth-core formula, not a closed or
maximal weighted-domain construction, and no polar/curved-frame claim is made.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped Matrix Matrix.Norms.Elementwise SchwartzMap ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2SingularModel
open SU2HilbertTrace SU2OneForm

attribute [local instance] LieRing.ofAssociativeRing
local instance singularModelModule : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

/-- The original actual H in the existing invariant Hilbert-su2 coordinates. -/
def hilbertGenerator : HilbertSU2 := WithLp.toLp 2 (1, (0 : ℂ))

@[simp] theorem hilbertGenerator_matrix : toMatrix hilbertGenerator = H := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix_apply, hilbertGenerator, coordinateMatrix, H]

theorem hilbertGenerator_norm : ‖hilbertGenerator‖ = 1 := by
  have h : ‖hilbertGenerator‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [hilbertGenerator]
  nlinarith [norm_nonneg hilbertGenerator]

/-- A real scalar covector becomes its actual diagonal su2-valued one-form. -/
def diagonalFormLift : (Base →L[ℝ] ℝ) →L[ℝ] RealForm := LinearMap.toContinuousLinearMap {
  toFun L := WithLp.toLp 2 (fun j => L (direction j) • hilbertGenerator)
  map_add' L M := by
    apply PiLp.ext
    intro j
    change (L (direction j) + M (direction j)) • hilbertGenerator = _
    exact add_smul _ _ _
  map_smul' c L := by
    apply PiLp.ext
    intro j
    change (c * L (direction j)) • hilbertGenerator = c • (L (direction j) • hilbertGenerator)
    exact mul_smul _ _ _ }

@[simp] theorem diagonalFormLift_component (L : Base →L[ℝ] ℝ) (j : Fin 4) :
    diagonalFormLift L j = L (direction j) • hilbertGenerator := rfl

theorem norm_diagonalFormLift_le (L : Base →L[ℝ] ℝ) : ‖diagonalFormLift L‖ ≤ 2 * ‖L‖ := by
  have hi (j : Fin 4) : ‖diagonalFormLift L j‖ ≤ ‖L‖ := by
    rw [diagonalFormLift_component, norm_smul, hilbertGenerator_norm, mul_one]
    have hn : ‖direction j‖ = 1 := (EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one j
    simpa only [hn, mul_one] using L.le_opNorm (direction j)
  have hs : ‖diagonalFormLift L‖ ^ 2 ≤ 4 * ‖L‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _j : Fin 4, ‖L‖ ^ 2 := Finset.sum_le_sum fun j _ =>
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hi j)
      _ = _ := by simp
  nlinarith [norm_nonneg (diagonalFormLift L), norm_nonneg L]

/-- The actual singular coefficient in the unchanged four-form Hilbert carrier. -/
def coefficient (omega : ℝ) (p : Base) : RealForm :=
  diagonalFormLift ((-omega) • SingularReference.angularForm p)

/-- Every coefficient entry is the original actual reference matrix on a standard basis vector. -/
theorem coefficient_matrix (omega : ℝ) (p : Base) (j : Fin 4) :
    toMatrix (coefficient omega p j) = SingularReference.referenceForm omega p (direction j) := by
  change toMatrix (((-omega) * SingularReference.angularForm p (direction j)) • hilbertGenerator) = _
  rw [map_smul, hilbertGenerator_matrix, SingularReference.referenceForm_apply, mul_smul]
  exact smul_comm _ _ _

/-- The coefficient really has the singular 1/r bound, outside the L4 perturbation class. -/
theorem coefficient_norm_le (omega : ℝ) {p : Base} (hp : p ∈ SingularReference.punctured) :
    ‖coefficient omega p‖ ≤ 2 * |omega| / SingularReference.radius p := by
  have h := norm_diagonalFormLift_le ((-omega) • SingularReference.angularForm p)
  rw [norm_smul, Real.norm_eq_abs, abs_neg, SingularReference.angularForm_norm hp] at h
  change ‖diagonalFormLift ((-omega) • SingularReference.angularForm p)‖ ≤ _
  convert h using 1; ring

/-- Genuine smoothness of the scalar angular covector off the removed axis. -/
theorem angularForm_contDiffAt {p : Base} (hp : p ∈ SingularReference.punctured) :
    ContDiffAt ℝ ∞ SingularReference.angularForm p := by
  have hi : ContDiffAt ℝ ∞ (fun q => (SingularReference.normalCoordinate q)⁻¹) p :=
    SingularReference.normalCoordinate.contDiff.contDiffAt.inv hp
  have hm : ContDiffAt ℝ ∞
      (fun q => ContinuousLinearMap.mul ℝ ℂ (SingularReference.normalCoordinate q)⁻¹) p :=
    (ContinuousLinearMap.mul ℝ ℂ).contDiff.contDiffAt.comp p hi
  exact contDiffAt_const.clm_comp (hm.clm_comp contDiffAt_const)

/-- The coefficient's regularity is proved on the actual punctured Euclidean model. -/
theorem coefficient_contDiffAt (omega : ℝ) {p : Base} (hp : p ∈ SingularReference.punctured) :
    ContDiffAt ℝ ∞ (coefficient omega) p :=
  diagonalFormLift.contDiff.contDiffAt.comp p ((angularForm_contDiffAt hp).const_smul (-omega))

/-- Continuous real linear realization of the unchanged four-dimensional derivative block. -/
def derivativeBlock : (Base →L[ℝ] RealForm) →L[ℝ] RealForm := LinearMap.toContinuousLinearMap {
  toFun := realApplyDerivative
  map_add' L M := by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [realApplyDerivative_components] <;> abel
  map_smul' c L := by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [realApplyDerivative_components, smul_add, smul_sub] }

@[simp] theorem derivativeBlock_apply (L : Base →L[ℝ] RealForm) :
    derivativeBlock L = realApplyDerivative L := rfl

/-- The original diagonal generator has zero actual self-commutator in Hilbert coordinates. -/
theorem bracket_generator_self : SU2HolderBracket.bracket hilbertGenerator hilbertGenerator = 0 := by
  apply toActual.injective
  apply Subtype.ext
  change toMatrix (SU2HolderBracket.bracket hilbertGenerator hilbertGenerator) = toMatrix 0
  rw [SU2HolderBracket.bracket_matrix, map_zero, sub_self]

theorem bracket_diagonal (a b : ℝ) :
    SU2HolderBracket.bracket (a • hilbertGenerator) (b • hilbertGenerator) = 0 := by
  simp only [map_smul, smul_apply, bracket_generator_self, smul_zero]

/-- The singular connection block does not constrain the diagonal H fields. -/
theorem connectionBlock_diagonal (omega : ℝ) (p : Base) (L : Base →L[ℝ] ℝ) :
    connectionBlock (coefficient omega p) (diagonalFormLift L) = 0 := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [connectionBlock, coefficient,
    diagonalFormLift, bracket_generator_self, -SU2HolderBracket.bracket_apply]

/-- Actual Cartesian normalized d*_A plus sqrt(2)d+_A expression on a genuine smooth core. -/
def principalCore (omega : ℝ) (a : 𝓢(Base, RealForm)) (p : Base) : RealForm :=
  realApplyDerivative (fderiv ℝ a p) + connectionBlock (coefficient omega p) (a p)

/-- Actual smoothness on the punctured model, with smooth core hypotheses discharged. -/
theorem principalCore_contDiffAt (omega : ℝ) (a : 𝓢(Base, RealForm)) {p : Base}
    (hp : p ∈ SingularReference.punctured) : ContDiffAt ℝ ∞ (principalCore omega a) p := by
  have hd : ContDiffAt ℝ ∞ (fun q => derivativeBlock (fderiv ℝ a q)) p :=
    derivativeBlock.contDiff.contDiffAt.comp p ((a.contDiffAt ⊤).fderiv_right (by simp))
  have hc := (connectionBlockBilinear.contDiff.contDiffAt.comp p
    (coefficient_contDiffAt omega hp)).clm_apply (a.contDiffAt ⊤)
  exact hd.add hc

/-- The actual principal expression has no support outside the smooth input's closed support. -/
theorem principalCore_support_subset (omega : ℝ) (a : 𝓢(Base, RealForm)) :
    Function.support (principalCore omega a) ⊆ tsupport (a : Base → RealForm) := by
  intro p hp
  by_contra hn
  apply hp
  rw [principalCore, fderiv_of_notMem_tsupport ℝ hn, image_eq_zero_of_notMem_tsupport hn]
  simp [realApplyDerivative, applyDerivative, connectionBlock]

/-- Compact support of a true smooth core is preserved by the singular expression. -/
theorem principalCore_hasCompactSupport (omega : ℝ) (a : 𝓢(Base, RealForm))
    (ha : HasCompactSupport (a : Base → RealForm)) : HasCompactSupport (principalCore omega a) :=
  ha.mono' (principalCore_support_subset omega a)

/-- For a core supported away from the axis, the actual output is continuous globally. -/
theorem principalCore_continuous (omega : ℝ) (a : 𝓢(Base, RealForm))
    (ha : tsupport (a : Base → RealForm) ⊆ SingularReference.punctured) :
    Continuous (principalCore omega a) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p ∈ tsupport (a : Base → RealForm)
  · exact (principalCore_contDiffAt omega a (ha hp)).continuousAt
  · have hn : p ∉ tsupport (principalCore omega a) := by
      exact fun h => hp ((closure_minimal (principalCore_support_subset omega a) (isClosed_tsupport _)) h)
    exact (HasFDerivAt.of_notMem_tsupport ℝ hn).continuousAt

/-- Native first-order entries use the original reference connection itself. -/
def nativeEntry (omega : ℝ) (a : 𝓢(Base, RealForm)) (p : Base) (i j : Fin 4) : Matrix2 :=
  (GaugeGeometry.coordinateNativeDerivative (SingularReference.referenceForm omega)
    (SingularReference.referenceForm_mem_su2 omega)
    (fun q => actualComponent j (a q)) p (direction i) : Matrix2)

/-- Differentiability comes from the actual Schwartz field, not from a totalized derivative formula. -/
theorem nativeEntry_formula (omega : ℝ) (a : 𝓢(Base, RealForm)) (p : Base) (i j : Fin 4) :
    nativeEntry omega a p i j = toMatrix (fderiv ℝ a p (direction i) j) +
      (toMatrix (coefficient omega p i) * toMatrix (a p j) -
        toMatrix (a p j) * toMatrix (coefficient omega p i)) := by
  have hs : DifferentiableAt ℝ (fun q => actualComponent j (a q)) p :=
    (actualComponent j).differentiableAt.comp p a.differentiableAt
  rw [nativeEntry, GaugeGeometry.coordinateNativeDerivative_matrix_apply _ _ _ _ _ hs,
    GaugeGeometry.adjointCovariantDerivative, component_matrix_fderiv, coefficient_matrix]
  rfl

/-- Literal oriented four-dimensional normalized Coulomb/selfdual rows. -/
def nativeRows (omega : ℝ) (a : 𝓢(Base, RealForm)) (p : Base) : Fin 4 → Matrix2 :=
  ![-nativeEntry omega a p 0 0 - nativeEntry omega a p 1 1 - nativeEntry omega a p 2 2 - nativeEntry omega a p 3 3,
    nativeEntry omega a p 0 1 - nativeEntry omega a p 1 0 + nativeEntry omega a p 2 3 - nativeEntry omega a p 3 2,
    nativeEntry omega a p 0 2 - nativeEntry omega a p 2 0 + nativeEntry omega a p 3 1 - nativeEntry omega a p 1 3,
    nativeEntry omega a p 0 3 - nativeEntry omega a p 3 0 + nativeEntry omega a p 1 2 - nativeEntry omega a p 2 1]

/-- All derivative signs and sixteen commutator entries agree with the actual native connection. -/
theorem principalCore_native (omega : ℝ) (a : 𝓢(Base, RealForm)) (p : Base) :
    (fun j => toMatrix (principalCore omega a p j)) = nativeRows omega a p := by
  funext j
  fin_cases j <;>
    simp [principalCore, realApplyDerivative_components, connectionBlock, nativeRows, nativeEntry_formula,
      SU2HolderBracket.bracket_matrix, map_add, map_sub, map_neg,
      -SU2HolderBracket.bracket_apply, -SU2HilbertTrace.adjoint_apply,
      -SU2HilbertTrace.toMatrix_apply] <;> abel

/-- A genuine pointwise principal-coefficient bound with the singular inverse radius retained. -/
theorem principal_connection_bound (omega : ℝ) {p : Base} (hp : p ∈ SingularReference.punctured)
    (v : RealForm) :
    ‖connectionBlock (coefficient omega p) v‖ ≤
      (8 * |omega| / SingularReference.radius p) * ‖v‖ := by
  have h := norm_connectionBlock_le (coefficient omega p) v
  have hcoef := mul_le_mul_of_nonneg_right (coefficient_norm_le omega hp) (norm_nonneg v)
  calc
    _ ≤ 4 * ‖coefficient omega p‖ * ‖v‖ := h
    _ ≤ 4 * (2 * |omega| / SingularReference.radius p * ‖v‖) := by linarith
    _ = _ := by ring

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2SingularModel
