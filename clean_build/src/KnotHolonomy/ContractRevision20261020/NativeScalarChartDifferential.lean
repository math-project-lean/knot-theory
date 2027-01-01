import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeFrames
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! The derivative in a fixed original chart direction is the original
manifold derivative evaluated on the original chartFrame. This is the exact
scalar chain rule needed to identify the native weak partial coefficient. -/
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- Exact scalar chain rule through the actual inverse chart, with the
literal chartFrame from the original geometry definition. -/
theorem nativeScalarChartDerivative
    (q : M) (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) q).target)
    (f : M → ℝ)
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f ((extChartAt (𝓡 n) q).symm z))
    (i : Fin n) :
    fderiv ℝ (fun w => f ((extChartAt (𝓡 n) q).symm w)) z
        (EuclideanSpace.basisFun (Fin n) ℝ i) =
      mvfderiv (𝓡 n) f ((extChartAt (𝓡 n) q).symm z) (chartFrame q z i) := by
  have hinverse :=
    ((contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) q hz).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hz)).mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply z hf hinverse
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm
      (EuclideanSpace.basisFun (Fin n) ℝ i))
  simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    Function.comp_def, chartFrame] using h

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
