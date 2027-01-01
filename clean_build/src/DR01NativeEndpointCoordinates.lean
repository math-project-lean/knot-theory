import DR01NativeWithinCoordinates
import DR01CartanAlgebra
import DR01ProductChartDerivative
import DR01HomotopySlice

noncomputable section
set_option autoImplicit false

open Set Function Manifold ContinuousAlternatingMap
open scoped Manifold Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

open SC01 NativeWithin

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
  {P : ℝ × M → M}
  (hP : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ P (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)))

include hP in
/-- Spatial restriction in the original product chart agrees with the
original pullback by a closed-interval time slice. -/
theorem nativeWithinCoordinate_spatial (k : ℕ) (a : PointForms (M := M) I k)
    (p : M) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) {z : E}
    (hz : z ∈ (extChartAt I p).target) :
    spatialComponent k (nativeCoordinate (𝓘(ℝ, ℝ).prod I) k
      (rawPullbackWithin I (𝓘(ℝ, ℝ).prod I)
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) P k a) (0, p) (t, z)) =
      nativeCoordinate I k (rawPullback I I (fun y => P (t, y)) k a) p z := by
  have hpoint : (extChartAt (𝓘(ℝ, ℝ).prod I) (0, p)).symm (t, z) =
      (t, (extChartAt I p).symm z) := by
    rw [extChartAt_prod, extChartAt_model_space_eq_id]
    rfl
  ext v
  unfold nativeCoordinate rawPullbackWithin rawPullback
  dsimp only
  simp only [spatialComponent_apply, compContinuousLinearMap_apply]
  rw [hpoint, productChart_inverse_derivative I 0 p t hz]
  change a (P (t, (extChartAt I p).symm z))
      (fun i => (mfderivWithin (𝓘(ℝ, ℝ).prod I) I P
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) (t, (extChartAt I p).symm z))
          (0, (mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) z) (v i))) =
    a (P (t, (extChartAt I p).symm z))
      (fun i => (mfderiv I I (fun y => P (t, y)) ((extChartAt I p).symm z))
        ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) z) (v i)))
  rw [homotopySlice_mfderiv I hP t ht]
  rfl

#print axioms nativeWithinCoordinate_spatial

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
