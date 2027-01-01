import KnotHolonomy.ContractRevision20261020.NativeSharpCommutatorBound
import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorNorms
import KnotHolonomy.ContractRevision20261020.PositiveWeightMetricCoefficients

/-! Global pointwise control of the SAME constructed curvature in the
original metric coefficient norm.  Every ordered tangent pair is retained.
This is the actual L2/L4 polynomial estimate needed for finite-energy and
closed-graph passage; it does not assume finite energy of the answer. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeCurvatureMetricBounds
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeWeakCurvatureConstruction NativeSharpCommutatorBound NativeMetricCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

private theorem four_term_square_bound (a b c d : ℝ) :
    (a + b + c + d)^2 ≤ 4 * (a^2 + b^2 + c^2 + d^2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

include J in
theorem actualWeakCurvature_value_sq_bound
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ X Y : TangentSpace (𝓡 4) q,
    ‖actualWeakCurvature E a da Fref q ![X, Y]‖^2 ≤
      4 * ‖Fref q ![X, Y]‖^2 +
        4 * ‖da q ![X, Y]‖^2 + 4 * ‖da q ![Y, X]‖^2 +
        16 * ‖a q ![X]‖^2 * ‖a q ![Y]‖^2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro X Y
  have h := actualWeakCurvature_norm_bound_two E J a da Fref q X Y
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
  apply hs.trans
  have hfour := four_term_square_bound ‖Fref q ![X, Y]‖
    ‖da q ![X, Y]‖ ‖da q ![Y, X]‖ (2 * ‖a q ![X]‖ * ‖a q ![Y]‖)
  nlinarith

variable (g : ASDGeometry.Metric G)

/-- The genuine nonlinear term is controlled in the exact norm used by
the original Sobolev jets, with the original Frobenius fiber metric. -/
theorem actualWeakCurvature_nativeCoefficient_sq_bound
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (fun r => (actualWeakCurvature E a da Fref r).toContinuousMultilinearMap) q‖^2 ≤
      4 * ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
        (fun r => (Fref r).toContinuousMultilinearMap) q‖^2 +
      8 * ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g da q‖^2 +
      16 * ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g a q‖^4 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  change ‖CovariantWeakSobolev.weightedTensor AdjointModel g
      KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1)
      (fun r => (actualWeakCurvature E a da Fref r).toContinuousMultilinearMap) q‖^2 ≤
    4 * ‖CovariantWeakSobolev.weightedTensor AdjointModel g
      KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1)
      (fun r => (Fref r).toContinuousMultilinearMap) q‖^2 +
    8 * ‖CovariantWeakSobolev.weightedTensor AdjointModel g
      KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1) da q‖^2 +
    16 * ‖CovariantWeakSobolev.weightedTensor AdjointModel g
      KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1) a q‖^4
  rw [show ‖CovariantWeakSobolev.weightedTensor AdjointModel g
    KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1) a q‖^4 =
    (‖CovariantWeakSobolev.weightedTensor AdjointModel g
      KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1) a q‖^2)^2 by ring]
  rw [actualWeightedTwoTensor_norm_sq, actualWeightedTwoTensor_norm_sq,
    actualWeightedTwoTensor_norm_sq, actualWeightedOneTensor_norm_sq]
  simp only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      actualWeakCurvature_value_sq_bound E J a da Fref q
        (CovariantSobolev.metricFrame g q i) (CovariantSobolev.metricFrame g q j)))
  apply hsum.trans_eq
  have hswap : (∑ i : Fin 4, ∑ j : Fin 4,
      ‖da q ![CovariantSobolev.metricFrame g q j, CovariantSobolev.metricFrame g q i]‖^2) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        ‖da q ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q j]‖^2 :=
    Finset.sum_comm
  have hquad : (∑ i : Fin 4, ∑ j : Fin 4,
      16 * ‖a q ![CovariantSobolev.metricFrame g q i]‖^2 *
        ‖a q ![CovariantSobolev.metricFrame g q j]‖^2) =
      16 * (∑ i : Fin 4, ‖a q ![CovariantSobolev.metricFrame g q i]‖^2)^2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  simp only [Finset.sum_add_distrib]
  rw [hquad]
  simp only [← Finset.mul_sum, hswap]
  ring

#print axioms actualWeakCurvature_value_sq_bound
#print axioms actualWeakCurvature_nativeCoefficient_sq_bound

end KnotHolonomy.ContractRevision20261020.NativeCurvatureMetricBounds
