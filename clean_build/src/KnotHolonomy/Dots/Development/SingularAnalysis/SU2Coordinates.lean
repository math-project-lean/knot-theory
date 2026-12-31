import KnotHolonomy.Dots.Development.MatrixNormBridge.FrozenCalculus
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# The actual su(2) max-norm coordinate split

This upgrades the frozen real-linear coordinateEquiv using the proved
Elementwise matrix norm formula. It does not assign a complex vector-space
structure to su(2), nor identify the max norm with a Hilbert norm. The diagonal
real summand and off-diagonal complex root summand remain visibly separate.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.Elementwise
open MeasureTheory
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.MatrixNormBridge

namespace KnotHolonomy.Dots.Development.SingularAnalysis
namespace SU2Coordinates

attribute [local instance] LieRing.ofAssociativeRing

local instance : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

/-- The existing su(2) subtype carries the inherited finite-dimensional real normed structure. -/
theorem su2_finiteDimensional : FiniteDimensional ℝ su2 := inferInstance

theorem su2_complete : CompleteSpace su2 := inferInstance

/-- Actual bounded inclusion into the unchanged Elementwise Matrix2 coefficient space. -/
def inclusion : su2 →L[ℝ] Matrix2 := su2.toSubmodule.subtypeL

@[simp] theorem inclusion_apply (A : su2) : inclusion A = (A : Matrix2) := rfl

@[simp] theorem norm_inclusion_apply (A : su2) : ‖inclusion A‖ = ‖A‖ := rfl

theorem norm_inclusion_le : ‖inclusion‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  simp only [norm_inclusion_apply, one_mul, le_rfl]

theorem inclusion_injective : Function.Injective inclusion := Subtype.val_injective

/-- Exact isometry of the existing real su(2) space and the existing max product coordinates. -/
def coordinateIsometry : (ℝ × ℂ) ≃ₗᵢ[ℝ] su2 where
  toLinearEquiv := coordinateEquiv
  norm_map' p := by
    change ‖asElementwise (coordinateMatrix p)‖ = max ‖p.1‖ ‖p.2‖
    exact elementwise_norm_coordinateMatrix p

def coordinates : su2 ≃ₗᵢ[ℝ] (ℝ × ℂ) := coordinateIsometry.symm

theorem norm_su2_coordinates (A : su2) : ‖A‖ = max ‖(coordinates A).1‖ ‖(coordinates A).2‖ :=
  (coordinates.norm_map A).symm

@[simp] theorem coordinateIsometry_coe (p : ℝ × ℂ) :
    (coordinateIsometry p : Matrix2) = coordinateMatrix p := rfl

@[simp] theorem coordinates_apply (A : su2) : coordinates A = matrixCoordinates A := rfl

def diagonalProjection : su2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ).comp coordinates.toContinuousLinearEquiv.toContinuousLinearMap

def rootProjection : su2 →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℝ ℂ).comp coordinates.toContinuousLinearEquiv.toContinuousLinearMap

def diagonalInjection : ℝ →L[ℝ] su2 :=
  coordinateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ ℝ ℂ)

def rootInjection : ℂ →L[ℝ] su2 :=
  coordinateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)

@[simp] theorem norm_diagonalInjection (a : ℝ) : ‖diagonalInjection a‖ = ‖a‖ := by
  change ‖coordinateIsometry (a, 0)‖ = _
  rw [coordinateIsometry.norm_map]
  simp

@[simp] theorem norm_rootInjection (z : ℂ) : ‖rootInjection z‖ = ‖z‖ := by
  change ‖coordinateIsometry (0, z)‖ = _
  rw [coordinateIsometry.norm_map]
  simp

@[simp] theorem diagonalInjection_coe (a : ℝ) : (diagonalInjection a : Matrix2) = a • H := by
  change coordinateMatrix (a, 0) = _
  rw [coordinateMatrix_eq]
  have hz : X (0 : ℂ) = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  rw [hz, add_zero]

@[simp] theorem rootInjection_coe (z : ℂ) : (rootInjection z : Matrix2) = X z := by
  change coordinateMatrix (0, z) = _
  rw [coordinateMatrix_eq]
  simp

theorem norm_diagonalProjection_le : ‖diagonalProjection‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  change ‖(coordinates A).1‖ ≤ 1 * ‖A‖
  rw [one_mul, norm_su2_coordinates]
  exact le_max_left _ _

theorem norm_rootProjection_le : ‖rootProjection‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  change ‖(coordinates A).2‖ ≤ 1 * ‖A‖
  rw [one_mul, norm_su2_coordinates]
  exact le_max_right _ _

/-- The splitting uses both actual summands; it never discards the diagonal stabilizer. -/
theorem reconstruct (A : su2) : diagonalInjection (diagonalProjection A) + rootInjection (rootProjection A) = A := by
  change coordinateIsometry ((coordinates A).1, 0) + coordinateIsometry (0, (coordinates A).2) = A
  rw [← map_add]
  have hp : ((coordinates A).1, (0 : ℂ)) + ((0 : ℝ), (coordinates A).2) = coordinates A := by
    ext <;> simp
  rw [hp]
  exact coordinateIsometry.apply_symm_apply A

variable {B : Type*} [MeasurableSpace B] (μ : Measure B)

/-- The genuine real su(2)-valued Bochner L² space, with its inherited Elementwise norm. -/
abbrev SU2L2 := Lp su2 2 μ

/-- Full L² coordinate map, retaining the pointwise max norm inside the Bochner integral. -/
def coordinateL2Forward : Lp (ℝ × ℂ) 2 μ →L[ℝ] SU2L2 μ :=
  coordinateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ

def coordinateL2Backward : SU2L2 μ →L[ℝ] Lp (ℝ × ℂ) 2 μ :=
  coordinates.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ

theorem norm_coordinateL2Forward (u : Lp (ℝ × ℂ) 2 μ) : ‖coordinateL2Forward μ u‖ = ‖u‖ := by
  have hp : ∀ᵐ p ∂μ, ‖coordinateL2Forward μ u p‖ = ‖u p‖ := by
    filter_upwards [coordinateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL u] with p h
    change coordinateL2Forward μ u p = _ at h
    rw [h]
    exact coordinateIsometry.norm_map (u p)
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hp.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (hp.mono fun _ h => h.ge))

@[simp] theorem coordinateL2_left (u : Lp (ℝ × ℂ) 2 μ) :
    coordinateL2Backward μ (coordinateL2Forward μ u) = u := by
  apply Lp.ext
  filter_upwards [coordinates.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
    (coordinateL2Forward μ u), coordinateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL u] with p hb hf
  change coordinateL2Backward μ (coordinateL2Forward μ u) p = _ at hb
  change coordinateL2Forward μ u p = _ at hf
  rw [hb, hf]
  exact coordinateIsometry.symm_apply_apply (u p)

@[simp] theorem coordinateL2_right (u : SU2L2 μ) :
    coordinateL2Forward μ (coordinateL2Backward μ u) = u := by
  apply Lp.ext
  filter_upwards [coordinateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
    (coordinateL2Backward μ u), coordinates.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL u] with p hf hb
  change coordinateL2Forward μ (coordinateL2Backward μ u) p = _ at hf
  change coordinateL2Backward μ u p = _ at hb
  rw [hf, hb]
  exact coordinateIsometry.apply_symm_apply (u p)

/-- Genuine real-linear Bochner isometry. Its source is L² of the pointwise product, not a max of global L² spaces. -/
def coordinateL2Isometry : Lp (ℝ × ℂ) 2 μ ≃ₗᵢ[ℝ] SU2L2 μ where
  toLinearEquiv := (ContinuousLinearEquiv.equivOfInverse (coordinateL2Forward μ) (coordinateL2Backward μ)
    (coordinateL2_left μ) (coordinateL2_right μ)).toLinearEquiv
  norm_map' := norm_coordinateL2Forward μ

/-- The root injection is a real-linear map; no invalid complex su(2) scalar action is used. -/
def rootL2Injection : Lp ℂ 2 μ →L[ℝ] SU2L2 μ := rootInjection.compLpL 2 μ

def diagonalL2Injection : Lp ℝ 2 μ →L[ℝ] SU2L2 μ := diagonalInjection.compLpL 2 μ

theorem norm_rootL2Injection (u : Lp ℂ 2 μ) : ‖rootL2Injection μ u‖ = ‖u‖ := by
  have hp : ∀ᵐ p ∂μ, ‖rootL2Injection μ u p‖ = ‖u p‖ := by
    filter_upwards [rootInjection.coeFn_compLpL u] with p h
    change rootL2Injection μ u p = _ at h
    rw [h]
    exact norm_rootInjection (u p)
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hp.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (hp.mono fun _ h => h.ge))

theorem norm_diagonalL2Injection (u : Lp ℝ 2 μ) : ‖diagonalL2Injection μ u‖ = ‖u‖ := by
  have hp : ∀ᵐ p ∂μ, ‖diagonalL2Injection μ u p‖ = ‖u p‖ := by
    filter_upwards [diagonalInjection.coeFn_compLpL u] with p h
    change diagonalL2Injection μ u p = _ at h
    rw [h]
    exact norm_diagonalInjection (u p)
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hp.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (hp.mono fun _ h => h.ge))

theorem su2L2_complete : CompleteSpace (SU2L2 μ) := inferInstance

end SU2Coordinates
end KnotHolonomy.Dots.Development.SingularAnalysis
