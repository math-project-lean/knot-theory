import KnotHolonomy.ContractRevision20261020.NativeLocalSobolevFour

/-! Finite coordinate control of the ORIGINAL scalar Frechet derivative.
This turns the actual localized four-dimensional Sobolev estimate into one
using the same literal coordinate derivatives that occur in weakPartial.
No substitute gradient, independent derivative, or off-chart extension is
introduced. -/
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal NNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {n : ℕ}

theorem nativeScalarLinearMap_norm_le_basis_sum (L : Model n →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i : Fin n, ‖L (EuclideanSpace.basisFun (Fin n) ℝ i)‖ := by
  apply L.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro v
  have hvalue : L v = ∑ i : Fin n, v i * L (EuclideanSpace.basisFun (Fin n) ℝ i) := by
    nth_rw 1 [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, smul_eq_mul]
  calc
    ‖L v‖ = ‖∑ i : Fin n, v i * L (EuclideanSpace.basisFun (Fin n) ℝ i)‖ := by rw [hvalue]
    _ ≤ ∑ i : Fin n, ‖v i * L (EuclideanSpace.basisFun (Fin n) ℝ i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, ‖v i‖ * ‖L (EuclideanSpace.basisFun (Fin n) ℝ i)‖ := by
      simp only [norm_mul]
    _ ≤ ∑ i : Fin n, ‖v‖ * ‖L (EuclideanSpace.basisFun (Fin n) ℝ i)‖ := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (norm_nonneg _)
    _ = (∑ i : Fin n, ‖L (EuclideanSpace.basisFun (Fin n) ℝ i)‖) * ‖v‖ := by
      rw [← Finset.mul_sum, mul_comm]

/-- The actual derivative field is bounded in L² by its finite list of
actual coordinate partials. All norms and the measure are the original ones. -/
theorem nativeScalarLinearMapField_eLpNorm_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (L : α → Model n →L[ℝ] ℝ) (hL : AEStronglyMeasurable L μ) :
    eLpNorm L 2 μ ≤ ∑ i : Fin n,
      eLpNorm (fun z => L z (EuclideanSpace.basisFun (Fin n) ℝ i)) 2 μ := by
  have hi (i : Fin n) : AEStronglyMeasurable
      (fun z => L z (EuclideanSpace.basisFun (Fin n) ℝ i)) μ :=
    (show Continuous (fun T : Model n →L[ℝ] ℝ =>
      T (EuclideanSpace.basisFun (Fin n) ℝ i)) from
        continuous_id.clm_apply continuous_const).comp_aestronglyMeasurable hL
  calc
    eLpNorm L 2 μ ≤ eLpNorm
        (fun z => ∑ i : Fin n, ‖L z (EuclideanSpace.basisFun (Fin n) ℝ i)‖) 2 μ := by
      apply eLpNorm_mono_ae hL
      apply Eventually.of_forall
      intro z
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
      exact nativeScalarLinearMap_norm_le_basis_sum (L z)
    _ ≤ ∑ i : Fin n,
        eLpNorm (fun z => ‖L z (EuclideanSpace.basisFun (Fin n) ℝ i)‖) 2 μ := by
      have heq : (fun z => ∑ i : Fin n, ‖L z (EuclideanSpace.basisFun (Fin n) ℝ i)‖) =
          ∑ i : Fin n, (fun z => ‖L z (EuclideanSpace.basisFun (Fin n) ℝ i)‖) := by
        funext z
        simp only [Finset.sum_apply]
      rw [heq]
      exact (eLpNorm_sum_le (μ := μ) (p := 2) (s := Finset.univ)
          (f := fun i : Fin n => fun z => ‖L z (EuclideanSpace.basisFun (Fin n) ℝ i)‖)
          (by norm_num))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi'
      exact eLpNorm_norm _ (hi i)

/-- The actual cutoff derivative on the right is now expressed in the
four original basis directions, ready for the original weak-partial formula. -/
theorem nativeLocalCutoff_L4_le_coordinate_derivatives
    (U : Set (Model 4)) (hU : IsOpen U) (f : Model 4 → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (ψ : Model 4 → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ U) :
    eLpNorm (fun z => ψ z * f z) 4 volume ≤
      nativeFourSobolevConstant * (∑ i : Fin 4,
        eLpNorm (fun z => fderiv ℝ (fun y => ψ y * f y) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 volume) := by
  have hp := nativeLocalCutoff_contDiff U hU f hf ψ hψ hsub
  apply (nativeLocalCutoff_eLpNorm_four_le U hU f hf ψ hψ hsupp hsub).trans
  exact mul_le_mul_right (nativeScalarLinearMapField_eLpNorm_le volume _
    (hp.continuous_fderiv (by simp)).aestronglyMeasurable) _

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
