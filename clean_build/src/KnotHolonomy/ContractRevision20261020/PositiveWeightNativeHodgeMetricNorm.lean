import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeHodgeFrame
import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorNorms
import KnotHolonomy.ContractRevision20261020.PositiveWeightMetricCoefficients

/-!
Norm identities for the original Hodge operator and original self-dual part,
in the original metric/fiber coefficients. The original ordered-pair tensor
norm is used, with its factor two; no differently normalized form norm occurs.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
universe u

section Norm
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem actualHalfSum_norm_sq_le (x y : F) :
    ‖(1 / 2 : ℝ) • (x + y)‖^2 ≤ (‖x‖^2 + ‖y‖^2) / 2 := by
  have hs := (sq_le_sq₀ (norm_nonneg (x + y))
    (add_nonneg (norm_nonneg x) (norm_nonneg y))).mpr (norm_add_le x y)
  rw [norm_smul, Real.norm_eq_abs]
  norm_num
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G)

/-- Isometry for all sixteen actual metric-frame entries of the original
Hodge formula, derived from its proved complementary-pair computation. -/
theorem nativeHodgeAt_metric_ordered_norm_sq (q : ASDGeometry.Complement G)
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      ‖ASDGeometry.hodgeAt G g q A
        ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q j]‖^2) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        ‖A ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q j]‖^2 := by
  rw [actualTwoForm_ordered_norm_sq, actualTwoForm_ordered_norm_sq,
    nativeHodgeAt_metricCoefficients]
  simp only [norm_smul, Real.norm_eq_abs, nativeOrientationSign_abs, one_mul]
  congr 1
  simp [actualTwoFormCoefficientHodge, ASDGeometry.complementaryPair, Fin.sum_univ_succ]
  ring

/-- The actual half-sum with the original Hodge operator is a contraction in
the original ordered-pair metric norm. -/
theorem nativeHalfHodge_metric_ordered_norm_sq_le (q : ASDGeometry.Complement G)
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      ‖((1 / 2 : ℝ) • (A + ASDGeometry.hodgeAt G g q A))
        ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q j]‖^2) ≤
      ∑ i : Fin 4, ∑ j : Fin 4,
        ‖A ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q j]‖^2 := by
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply]
  calc
    (∑ i : Fin 4, ∑ j : Fin 4,
      ‖(1 / 2 : ℝ) •
        (A ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q j] +
          ASDGeometry.hodgeAt G g q A
            ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q j])‖^2) ≤
        ∑ i : Fin 4, ∑ j : Fin 4,
          (‖A ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q j]‖^2 +
            ‖ASDGeometry.hodgeAt G g q A
              ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q j]‖^2) / 2 := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact actualHalfSum_norm_sq_le _ _
    _ = ((∑ i : Fin 4, ∑ j : Fin 4,
          ‖A ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q j]‖^2) +
        (∑ i : Fin 4, ∑ j : Fin 4,
          ‖ASDGeometry.hodgeAt G g q A
            ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q j]‖^2)) / 2 := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
    _ = _ := by rw [nativeHodgeAt_metric_ordered_norm_sq]; ring

end Norm

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G)

/-- The original Hodge formula is an isometry in the actual native tensor
coefficient norm, including the original adjoint-fiber metric normalization. -/
theorem nativeHodge_nativeCoefficient_norm_sq
    (A : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (fun r => (ASDGeometry.hodgeAt G g r (A r)).toContinuousMultilinearMap) q‖^2 =
        ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
          (fun r => (A r).toContinuousMultilinearMap) q‖^2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  change ‖CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
    KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1)
      (fun r => (ASDGeometry.hodgeAt G g r (A r)).toContinuousMultilinearMap) q‖^2 =
    ‖CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1)
      (fun r => (A r).toContinuousMultilinearMap) q‖^2
  rw [actualWeightedTwoTensor_norm_sq, actualWeightedTwoTensor_norm_sq]
  simp only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap]
  exact nativeHodgeAt_metric_ordered_norm_sq G g q (A q)

/-- Contraction of the original self-dual projection in the actual coefficient
norm. This is attached to the same original form and metric, with no free
Hodge operator supplied as an assumption. -/
theorem nativeSelfDualPart_nativeCoefficient_sq_le
    (A : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (fun r => (ASDClosedGraph.selfDualPart E g A r).toContinuousMultilinearMap) q‖^2 ≤
        ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
          (fun r => (A r).toContinuousMultilinearMap) q‖^2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  change ‖CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
    KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1)
      (fun r => (ASDClosedGraph.selfDualPart E g A r).toContinuousMultilinearMap) q‖^2 ≤
    ‖CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1)
      (fun r => (A r).toContinuousMultilinearMap) q‖^2
  rw [actualWeightedTwoTensor_norm_sq, actualWeightedTwoTensor_norm_sq]
  simp only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap]
  exact nativeHalfHodge_metric_ordered_norm_sq_le G g q (A q)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
