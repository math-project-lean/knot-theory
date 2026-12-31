import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomMetricRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CompactCoordinateFirstNorm

noncomputable section
open Set Function ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomMetricRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CompactCoordinateFirstNorm
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryMetricCoordinateFirstNorm

local instance : NormedAddCommGroup BodyHom := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ BodyHom := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (BodyHom →L[ℝ] ActualHomMetricCoordinates) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (BodyHom →L[ℝ] ActualHomMetricCoordinates) :=
  ContinuousLinearMap.toNormedSpace

local instance : NormedAddCommGroup (BodyValue →L[ℝ] ActualHomMetricCoordinates) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (BodyValue →L[ℝ] ActualHomMetricCoordinates) :=
  ContinuousLinearMap.toNormedSpace

private theorem smooth_metric_map_first_bound
    (M : Model 4 → BodyHom →L[ℝ] ActualHomMetricCoordinates)
    (L : Model 4 ≃L[ℝ] Model 4) (U K : Set (Model 4))
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hM : ContDiffOn ℝ ∞ M U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : Model 4 → BodyHom), ContDiffOn ℝ ∞ H U →
      ∀ z ∈ K,
        ‖M z (H z)‖ +
          ∑ j : Fin 4, ‖fderiv ℝ (fun w => M w (H w)) z
            (EuclideanSpace.basisFun (Fin 4) ℝ j)‖ ≤
        C * (‖affineBodyHomRead L (H z)‖ +
          ∑ j : Fin 4, ‖fderiv ℝ (fun w => affineBodyHomRead L (H w)) z
            (EuclideanSpace.basisFun (Fin 4) ℝ j)‖) := by
  let A (z : Model 4) : BodyValue →L[ℝ] ActualHomMetricCoordinates :=
    (M z).comp (affineBodyHomReturn L)
  have hA : ContDiffOn ℝ ∞ A U := hM.clm_comp contDiffOn_const
  obtain ⟨C,hC,hBound⟩ := same_compact_smooth_coordinate_change_bounds_its_first_jet
    A U K hU hK hKU hA (EuclideanSpace.basisFun (Fin 4) ℝ)
  refine ⟨C,hC,?_⟩
  intro H hH z hz
  let f : Model 4 → BodyValue := fun w => affineBodyHomRead L (H w)
  have hf : ContDiffOn ℝ ∞ f U := (affineBodyHomRead L).contDiff.comp_contDiffOn hH
  have heq : (fun w => A w (f w)) = (fun w => M w (H w)) := by
    funext w
    change M w (affineBodyHomReturn L (affineBodyHomRead L (H w))) = _
    exact congrArg (M w) ((same_affine_twelve_read_and_return_are_mutual_inverses L).1 (H w))
  have h := hBound f hf z hz
  rw [heq] at h
  rw [show A z (f z) = M z (H z) from congrFun heq z] at h
  exact h

/-- The actual same metric normalization and actual affine twelve-coordinate
fiber inverse have one uniform first-jet bound on a compact ordinary chart.
The smoothness hypothesis concerns the anchored read; the original
SmoothTensor supplies it without preferred-frame measurability. -/
theorem same_actual_metric_read_has_a_uniform_first_bound_by_its_affine_twelve_read
    {Knot : Representative} {disk : ImmersedDisk Knot}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G) :
    letI := ASDGeometry.complementCharts G
    letI := ASDGeometry.complementManifold G
    ∀ (a : ASDGeometry.Complement G) (L : Model 4 ≃L[ℝ] Model 4)
      (U K : Set (Model 4)), IsOpen U → IsCompact K → K ⊆ U →
      U ⊆ (extChartAt (𝓡 4) a).target →
      ∃ C : ℝ, 0 < C ∧ ∀ (H : Model 4 → BodyHom), ContDiffOn ℝ ∞ H U →
        ∀ z ∈ K,
          ‖actualHomMetricRead G g a z (H z)‖ +
            ∑ j : Fin 4, ‖fderiv ℝ (fun w => actualHomMetricRead G g a w (H w)) z
              (EuclideanSpace.basisFun (Fin 4) ℝ j)‖ ≤
          C * (‖affineBodyHomRead L (H z)‖ +
            ∑ j : Fin 4, ‖fderiv ℝ (fun w => affineBodyHomRead L (H w)) z
              (EuclideanSpace.basisFun (Fin 4) ℝ j)‖) := by
  letI := ASDGeometry.complementCharts G
  letI := ASDGeometry.complementManifold G
  intro a L U K hU hK hKU hUt
  exact smooth_metric_map_first_bound (actualHomMetricRead G g a) L U K hU hK hKU
    ((actualHomMetricRead_smooth G g a).mono hUt)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryMetricCoordinateFirstNorm
