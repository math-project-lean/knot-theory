import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Manifold
open scoped Manifold Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

/-- The inverse chart on the actual time-product manifold preserves the time
direction and uses exactly the original inverse spatial chart derivative. -/
theorem productChart_inverse_derivative (t₀ : ℝ) (p : M) (t : ℝ) {z : E}
    (hz : z ∈ (extChartAt I p).target) :
    mfderivWithin 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I)
      (extChartAt (𝓘(ℝ, ℝ).prod I) (t₀, p)).symm
      (range (𝓘(ℝ, ℝ).prod I)) (t, z) =
      (ContinuousLinearMap.id ℝ ℝ).prodMap
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) z) := by
  have hm := mdifferentiableWithinAt_extChartAt_symm (I := I) hz
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, E) (range I) z :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr
      (I.uniqueDiffOn z (extChartAt_target_subset_range p hz))
  have hid : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) univ t :=
    mdifferentiableWithinAt_id
  have hp := mfderivWithin_prodMap (p := (t, z)) hid hm
    (uniqueMDiffWithinAt_univ 𝓘(ℝ, ℝ)) hu
  rw [mfderivWithin_id (uniqueMDiffWithinAt_univ 𝓘(ℝ, ℝ))] at hp
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hp
  rw [extChartAt_prod, extChartAt_model_space_eq_id, ModelWithCorners.range_prod]
  simp only [PartialEquiv.prod_coe_symm, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    modelWithCornersSelf_coe, range_id]
  exact hp

#print axioms productChart_inverse_derivative

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
