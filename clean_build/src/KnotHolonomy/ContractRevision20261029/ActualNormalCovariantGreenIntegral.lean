import KnotHolonomy.ContractRevision20261029.ActualNormalCovariantGreen
import KnotHolonomy.ContractRevision20261029.ActualNormalRankTwoIntegration
import KnotHolonomy.ContractRevision20261029.ActualNormalCoverDensity

set_option maxHeartbeats 8000000

set_option synthInstance.maxHeartbeats 1000000

/-! Actual normal Green identity with the literal physical nu*rho.
Original geometry supplies smoothness/skewness of B and the precise
density. The tensor test alone supplies compact support. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalCovariantGreenIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeModelCovariantTensor NativeNormalCoverLeviCivita
open NativeCoverCoefficientCurvature NativeNormalCoverCovariantTensor NativeNormalChartVolume
open KnotHolonomy.ContractRevision20261029.ActualNormalRankTwoGreen
open KnotHolonomy.ContractRevision20261029.ActualNormalRankTwoIntegration
open KnotHolonomy.ContractRevision20261029.ActualNormalCovariantGreen
open KnotHolonomy.ContractRevision20261029.ActualNormalCoverDensity

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions) (s : Completion.Surface disk)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup

local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualNormalGreenFirstPairing
    (U : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) : ℝ :=
  let g := actualAtlasCoverSmoothMetric S hS s
  (nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
    ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
      (modelInverseMetric g z a c * modelInverseMetric g z b d) *
        inner ℝ (actualReferenceCoverCovariantTensor S hS s U z
          ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b])
          (twoCoefficient T c d z)

def actualNormalGreenSecondPairing
    (U : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) : ℝ :=
  let g := actualAtlasCoverSmoothMetric S hS s
  (nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
    ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
      (modelInverseMetric g z a c * modelInverseMetric g z b d) *
        inner ℝ (oneCoefficient U b z) (actualReferenceCoverCovariantTensor S hS s T z
          ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ c,
            EuclideanSpace.basisFun (Fin 4) ℝ d])

theorem actualNormalGreenPairings_eq_model
    (U : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) (hU : DifferentiableAt ℝ U z) (hT : DifferentiableAt ℝ T z) :
    actualNormalGreenFirstPairing S hS s U T z =
      modelRankTwoFirstPairing (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s)
        (oneCoefficient U) (twoCoefficient T) z ∧
    actualNormalGreenSecondPairing S hS s U T z =
      modelRankTwoSecondPairing (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s)
        (oneCoefficient U) (twoCoefficient T) z := by
  let g := actualAtlasCoverSmoothMetric S hS s
  let B := referenceCoverCoefficients S hS s
  have h1 (a b : Fin 4) : actualReferenceCoverCovariantTensor S hS s U z
      ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b] =
      modelOneDerivative g B (oneCoefficient U) a b z := by
    rw [oneCoefficient_covariantDerivative g B U z hU]
    convert actualModelCovariantTensor_basis g B U z ![a,b] using 1
    congr 1
    funext j
    fin_cases j <;> rfl
  have h2 (a c d : Fin 4) : actualReferenceCoverCovariantTensor S hS s T z
      ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ c,
        EuclideanSpace.basisFun (Fin 4) ℝ d] =
      modelTwoDerivative g B (twoCoefficient T) a c d z := by
    rw [twoCoefficient_covariantDerivative g B T z hT]
    convert actualModelCovariantTensor_basis g B T z ![a,c,d] using 1
    congr 1
    funext j
    fin_cases j <;> rfl
  constructor
  · simp only [actualNormalGreenFirstPairing,modelRankTwoFirstPairing,modelVolumeDensity,
      actualAtlasCoverSmoothMetric_sqrt_det,h1]
    rfl
  · simp only [actualNormalGreenSecondPairing,modelRankTwoSecondPairing,modelVolumeDensity,
      actualAtlasCoverSmoothMetric_sqrt_det,h2]
    rfl

/-- Actual SAME connection, SAME normal metric and SAME nu*rho measure.
There is no premise on a rough maximal-domain field in this test identity. -/
theorem actualNormalCovariantGreen_compact_integral
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPcover : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (U : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hU : ContDiff ℝ ∞ U) (hT : ContDiff ℝ ∞ T) (hTs : tsupport T ⊆ P) :
    IntegrableOn (actualNormalGreenFirstPairing S hS s U T) P ∧
      IntegrableOn (actualNormalGreenSecondPairing S hS s U T) P ∧
      (∫ z in P, actualNormalGreenFirstPairing S hS s U T z) =
        -(∫ z in P, actualNormalGreenSecondPairing S hS s U T z) := by
  let g := actualAtlasCoverSmoothMetric S hS s
  let B := referenceCoverCoefficients S hS s
  have hu (b : Fin 4) : ContDiff ℝ ∞ (oneCoefficient U b) := by
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) AdjointModel
      (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)).contDiff.comp hU
  have ht (c d : Fin 4) : ContDiff ℝ ∞ (twoCoefficient T c d) := by
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Model 4) AdjointModel
      ![EuclideanSpace.basisFun (Fin 4) ℝ c,EuclideanSpace.basisFun (Fin 4) ℝ d]).contDiff.comp hT
  have hts (c d : Fin 4) : tsupport (twoCoefficient T c d) ⊆ P := by
    apply closure_minimal ?_ hP.isClosed
    intro z hz
    by_contra hzP
    have hzT : T z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hzP (hTs h))
    apply hz
    simp only [twoCoefficient,hzT,ContinuousMultilinearMap.zero_apply]
  have hL : actualNormalGreenFirstPairing S hS s U T =
      modelRankTwoFirstPairing g B (oneCoefficient U) (twoCoefficient T) := by
    funext z
    exact (actualNormalGreenPairings_eq_model S hS s U T z
      (hU.differentiable (by simp) z) (hT.differentiable (by simp) z)).1
  have hR : actualNormalGreenSecondPairing S hS s U T =
      modelRankTwoSecondPairing g B (oneCoefficient U) (twoCoefficient T) := by
    funext z
    exact (actualNormalGreenPairings_eq_model S hS s U T z
      (hU.differentiable (by simp) z) (hT.differentiable (by simp) z)).2
  rw [hL,hR]
  exact modelRankTwoGreen_compact_integral g B P hP
    ((referenceCoverCoefficients_condition S hS s).1.continuousOn.mono hPcover)
    (fun z hz x y w => (referenceCoverCoefficients_condition S hS s).2.1 z (hPcover hz) w x y)
    (oneCoefficient U) (twoCoefficient T) hu ht hts

#print axioms actualNormalGreenPairings_eq_model
#print axioms actualNormalCovariantGreen_compact_integral
end KnotHolonomy.ContractRevision20261029.ActualNormalCovariantGreenIntegral
end
