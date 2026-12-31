import KnotHolonomy.ProofExecution20261113.OriginalOneConstantChangeAtTheCenterReadsAllSixRegularProbes

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 350000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryPositiveDensityAtTheCentreSuppliesAnActualNormalisingFrame

open scoped MatrixOrder in
private theorem factor_density (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.PosDef) :
    ∃ D : Matrix (Fin 4) (Fin 4) ℝ, A = D * Dᵀ ∧ IsUnit D.det := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg
  have h : A = Rᵀ * (Rᵀ)ᵀ := by
    rw [Matrix.transpose_transpose, hR, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨Rᵀ, h, isUnit_iff_ne_zero.mpr ?_⟩
  intro hz
  apply hA.det_pos.ne'
  rw [h, Matrix.det_mul, hz, zero_mul]

private theorem normalise_factor (A D : Matrix (Fin 4) (Fin 4) ℝ)
    (h : A = D * Dᵀ) (hd : IsUnit D.det) :
    Dᵀ * A⁻¹ * D = 1 ∧ D⁻¹ * A * (D⁻¹)ᵀ = 1 := by
  have ht : IsUnit (Dᵀ).det := by
    rw [Matrix.det_transpose]
    exact hd
  constructor
  · rw [h, Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ht,
      Matrix.one_mul, Matrix.nonsing_inv_mul _ hd]
  · rw [h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul,
      Matrix.transpose_nonsing_inv, Matrix.mul_nonsing_inv _ ht]

theorem every_positive_density_at_the_centre_supplies_an_actual_normalising_frame :
  ∀ A : Matrix (Fin 4) (Fin 4) ℝ, A.PosDef →
    ∃ J : Model 4 ≃L[ℝ] Model 4,
      let b := EuclideanSpace.basisFun (Fin 4) ℝ
      let E := fun j : Fin 4 => J (b j)
      let P : Matrix (Fin 4) (Fin 4) ℝ := fun i j => (E j).ofLp i
      IsUnit P.det ∧ P⁻¹ * A * (P⁻¹)ᵀ = 1 := by
  intro A hA
  obtain ⟨D, h, hd⟩ := factor_density A hA
  obtain ⟨hg, hn⟩ := normalise_factor A D h hd
  let F : Fin 4 → Model 4 := fun k => WithLp.toLp 2 (fun i => D i k)
  obtain ⟨J, hJ, _⟩ :=
    OriginalOneConstantChangeAtTheCenterReadsAllSixRegularProbes.one_constant_change_at_the_center_reads_all_six_regular_probes
      F A⁻¹ hg
  refine ⟨J, ?_⟩
  intro b E P
  have hp : P = D := by
    ext i j
    change (J (EuclideanSpace.basisFun (Fin 4) ℝ j)).ofLp i = D i j
    exact congrArg (fun v : Model 4 => v.ofLp i) (hJ j)
  rw [hp]
  exact ⟨hd, hn⟩

private theorem checkedExpected :
  ∀ A : Matrix (Fin 4) (Fin 4) ℝ, A.PosDef →
    ∃ J : Model 4 ≃L[ℝ] Model 4,
      let b := EuclideanSpace.basisFun (Fin 4) ℝ
      let E := fun j : Fin 4 => J (b j)
      let P : Matrix (Fin 4) (Fin 4) ℝ := fun i j => (E j).ofLp i
      IsUnit P.det ∧ P⁻¹ * A * (P⁻¹)ᵀ = 1 := every_positive_density_at_the_centre_supplies_an_actual_normalising_frame

end KnotHolonomy.ProofExecution20261113.OriginalEveryPositiveDensityAtTheCentreSuppliesAnActualNormalisingFrame
