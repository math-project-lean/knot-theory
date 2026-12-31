import KnotHolonomy.Dots.Development.SingularAnalysis.SU2PhysicalDomain
import KnotHolonomy.Dots.Development.SingularAnalysis.CoulombASDNormalization

/-!
# Literal Hilbert su(2) one-form coefficients on the fixed Euclidean four-space

The form-index norm is the Euclidean sum of four coefficient norms. Colour and
form indices are kept explicit. The existing scalar Coulomb block is used only
through proved coordinate projections, never identified with this twelve-real-
dimensional coefficient space without a bridge.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Analysis.SU2AngularConnection

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
open SU2HilbertTrace

attribute [local instance] LieRing.ofAssociativeRing

abbrev Base := KnotHolonomy.Dots.SharedGeometry.E4
abbrev ComplexForm := PiLp 2 (fun _ : Fin 4 => SU2ComplexCoefficient.Color)
abbrev RealForm := PiLp 2 (fun _ : Fin 4 => HilbertSU2)

/-- Projection of a colour component, preserving the four form indices. -/
def colorProjection (c : Fin 3) : ComplexForm →L[ℂ] CoulombASD.Coeff :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => WithLp.toLp 2 (fun i => a i c)
    map_add' := by intros; ext i; rfl
    map_smul' := by intros; ext i; rfl }

@[simp] theorem colorProjection_apply (c : Fin 3) (a : ComplexForm) (i : Fin 4) :
    colorProjection c a i = a i c := rfl

/-- Exact Hilbert norm decomposition; no product/max norm is substituted. -/
theorem complex_norm_sq_colors (a : ComplexForm) :
    ‖a‖ ^ 2 = ∑ c : Fin 3, ‖colorProjection c a‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, colorProjection_apply]
  exact Finset.sum_comm

/-- The physical real coefficient inclusion, independently on each form index. -/
def realEmbedding : RealForm →ₗᵢ[ℝ] ComplexForm where
  toLinearMap := {
    toFun := fun a => WithLp.toLp 2 (fun i => SU2ComplexCoefficient.realEmbedding (a i))
    map_add' a b := by
      apply PiLp.ext; intro i
      exact map_add SU2ComplexCoefficient.realEmbedding (a i) (b i)
    map_smul' c a := by
      apply PiLp.ext; intro i
      exact map_smul SU2ComplexCoefficient.realEmbedding c (a i) }
  norm_map' a := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    conv_lhs => rw [PiLp.norm_sq_eq_of_L2]
    conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
    change (∑ i : Fin 4, ‖SU2ComplexCoefficient.realEmbedding (a i)‖ ^ 2) = ∑ i, ‖a i‖ ^ 2
    simp only [SU2ComplexCoefficient.realEmbedding.norm_map]

@[simp] theorem realEmbedding_apply (a : RealForm) (i : Fin 4) :
    realEmbedding a i = SU2ComplexCoefficient.realEmbedding (a i) := rfl

/-- Explicit real recovery, without requiring the input to be physical. -/
def realRecoveryLinear : ComplexForm →ₗ[ℝ] RealForm where
  toFun a := WithLp.toLp 2 (fun i => SU2ComplexCoefficient.realRecovery (a i))
  map_add' a b := by
    apply PiLp.ext; intro i
    exact map_add SU2ComplexCoefficient.realRecovery (a i) (b i)
  map_smul' c a := by
    apply PiLp.ext; intro i
    exact map_smul SU2ComplexCoefficient.realRecovery c (a i)

theorem norm_realRecoveryLinear_le (a : ComplexForm) : ‖realRecoveryLinear a‖ ≤ ‖a‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  conv_lhs => rw [PiLp.norm_sq_eq_of_L2]
  conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i hi
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (SU2ComplexCoefficient.norm_realRecover_le (a i))

def realRecovery : ComplexForm →L[ℝ] RealForm :=
  realRecoveryLinear.mkContinuous 1 (fun a => by simpa using norm_realRecoveryLinear_le a)

@[simp] theorem realRecovery_apply (a : ComplexForm) (i : Fin 4) :
    realRecovery a i = SU2ComplexCoefficient.realRecovery (a i) := rfl

theorem norm_realRecovery_le : ‖realRecovery‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp] theorem realRecovery_realEmbedding (a : RealForm) : realRecovery (realEmbedding a) = a := by
  ext i
  exact SU2ComplexCoefficient.realRecover_realEmbed (a i)

/-- Physical-space conjugation, not a pointwise reality claim about Fourier transforms. -/
def conjugation : ComplexForm ≃ₗᵢ[ℝ] ComplexForm where
  toLinearEquiv := {
    toFun := fun a => WithLp.toLp 2 (fun i => SU2ComplexCoefficient.conjugation (a i))
    invFun := fun a => WithLp.toLp 2 (fun i => SU2ComplexCoefficient.conjugation (a i))
    left_inv := by intro a; ext i c; simp
    right_inv := by intro a; ext i c; simp
    map_add' := by intros; ext i c; simp
    map_smul' := by intros; ext i c; simp }
  norm_map' a := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    conv_lhs => rw [PiLp.norm_sq_eq_of_L2]
    conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
    change (∑ i : Fin 4, ‖SU2ComplexCoefficient.conjugation (a i)‖ ^ 2) = ∑ i, ‖a i‖ ^ 2
    simp only [SU2ComplexCoefficient.conjugation.norm_map]

@[simp] theorem conjugation_apply (a : ComplexForm) (i : Fin 4) :
    conjugation a i = SU2ComplexCoefficient.conjugation (a i) := rfl

theorem conjugation_complex_smul (c : ℂ) (a : ComplexForm) :
    conjugation (c • a) = star c • conjugation a := by
  ext i j
  exact congrArg (fun z : SU2ComplexCoefficient.Color => z j)
    (SU2ComplexCoefficient.conjugation_complex_smul c (a i))

theorem realEmbedding_realRecovery_of_real (a : ComplexForm) (ha : conjugation a = a) :
    realEmbedding (realRecovery a) = a := by
  apply PiLp.ext
  intro i
  apply SU2ComplexCoefficient.realEmbed_realRecover_of_real
  exact congrArg (fun z : ComplexForm => z i) ha

@[simp] theorem conjugation_realEmbedding (a : RealForm) : conjugation (realEmbedding a) = realEmbedding a := by
  ext i c
  exact congrArg (fun z : SU2ComplexCoefficient.Color => z c)
    (SU2ComplexCoefficient.realConjugate_realEmbed (a i))

/-- The actual Euclidean covector with literal matrix coefficients, in the shared local form type. -/
def matrixFormLinear (a : RealForm) : Base →ₗ[ℝ] Matrix2 where
  toFun x := ∑ i : Fin 4, x i • toMatrix (a i)
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [mul_smul, Finset.smul_sum]

def matrixForm (a : RealForm) : Base →L[ℝ] Matrix2 := (matrixFormLinear a).toContinuousLinearMap

@[simp] theorem matrixForm_basis (a : RealForm) (i : Fin 4) :
    matrixForm a (EuclideanSpace.basisFun (Fin 4) ℝ i) = toMatrix (a i) := by
  simp [matrixForm, matrixFormLinear, EuclideanSpace.basisFun_apply]

/-- The one-form Hilbert pairing is exactly the sum of normalized actual matrix traces. -/
theorem real_inner_trace (a b : RealForm) :
    ⟪a, b⟫_ℝ = ∑ i : Fin 4, -(1 / 2 : ℝ) *
      (Matrix.trace (matrixForm a (EuclideanSpace.basisFun (Fin 4) ℝ i) *
        matrixForm b (EuclideanSpace.basisFun (Fin 4) ℝ i))).re := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [matrixForm_basis, matrixForm_basis, inner_eq_neg_half_trace]

/-- The local covector is valued in the unchanged actual real Lie algebra. -/
theorem matrixForm_mem_su2 (a : RealForm) (x : Base) : matrixForm a x ∈ su2 := by
  change (∑ i : Fin 4, x i • toMatrix (a i)) ∈ su2.toSubmodule
  apply Submodule.sum_mem
  intro i hi
  exact su2.toSubmodule.smul_mem (x i) (toActual (a i)).property

/-- A genuine bounded real-linear coefficient-to-local-form map for the existing gauge ABI. -/
def matrixFormMap : RealForm →L[ℝ] (Base →L[ℝ] Matrix2) :=
  LinearMap.toContinuousLinearMap {
    toFun := matrixForm
    map_add' a b := by
      apply ContinuousLinearMap.ext
      intro x
      change (∑ i : Fin 4, x i • toMatrix (a i + b i)) =
        (∑ i : Fin 4, x i • toMatrix (a i)) + ∑ i : Fin 4, x i • toMatrix (b i)
      simp only [map_add, smul_add, Finset.sum_add_distrib]
    map_smul' c a := by
      apply ContinuousLinearMap.ext
      intro x
      change (∑ i : Fin 4, x i • toMatrix (c • a i)) = c • ∑ i : Fin 4, x i • toMatrix (a i)
      simp only [map_smul, Finset.smul_sum, smul_smul]
      congr 1
      ext i
      rw [mul_comm] }

@[simp] theorem matrixFormMap_apply (a : RealForm) : matrixFormMap a = matrixForm a := rfl

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
