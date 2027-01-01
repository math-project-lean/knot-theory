import KnotHolonomy.ContractRevision20261020.NativeSharpCommutatorBound
import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorNorms
import KnotHolonomy.ContractRevision20261020.PositiveWeightMetricCoefficients

/-! Exact stability of the same actual curvature polynomial. The reference
curvature is shared and cancels. The resulting original coefficient estimate
is the one needed to pass genuine core curvatures to the L2 limit from the
same first-jet L2 limit and the same one-form L4 limit. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeCurvatureDifferenceBounds
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeWeakCurvatureConstruction NativeSharpCommutatorBound NativeMetricCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u v
variable (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

theorem actualCommutator_sub_sub (A B C D : AdjointFiber V) :
    actualCommutator V A B - actualCommutator V C D =
      actualCommutator V (A-C) B + actualCommutator V C (B-D) := by
  change commutatorContinuous V A B - commutatorContinuous V C D =
    commutatorContinuous V (A-C) B + commutatorContinuous V C (B-D)
  simp only [map_sub, ContinuousLinearMap.sub_apply]
  abel

private theorem four_term_square_bound (a b c d : ℝ) :
    (a + b + c + d)^2 ≤ 4 * (a^2 + b^2 + c^2 + d^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

theorem actualWeakCurvature_difference_value
    (a b : ASDAdjoint.CovariantTensor E 1)
    (da db : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ X Y : TangentSpace (𝓡 4) q,
      actualWeakCurvature E a da Fref q ![X,Y] -
          actualWeakCurvature E b db Fref q ![X,Y] =
        (da q ![X,Y] - db q ![X,Y]) - (da q ![Y,X] - db q ![Y,X]) +
          actualCommutator (E.Fiber q) (a q ![X] - b q ![X]) (a q ![Y]) +
          actualCommutator (E.Fiber q) (b q ![X]) (a q ![Y] - b q ![Y]) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro X Y
  simp only [actualWeakCurvature, ContinuousAlternatingMap.add_apply,
    antisymmetricDerivative_apply, connectionCommutator_apply]
  calc
    _ = (da q ![X,Y] - db q ![X,Y]) - (da q ![Y,X] - db q ![Y,X]) +
        (actualCommutator (E.Fiber q) (a q ![X]) (a q ![Y]) -
          actualCommutator (E.Fiber q) (b q ![X]) (b q ![Y])) := by abel
    _ = _ := by rw [actualCommutator_sub_sub]; abel

include J in
theorem actualWeakCurvature_difference_norm_bound
    (a b : ASDAdjoint.CovariantTensor E 1)
    (da db : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ X Y : TangentSpace (𝓡 4) q,
      ‖actualWeakCurvature E a da Fref q ![X,Y] -
          actualWeakCurvature E b db Fref q ![X,Y]‖ ≤
        ‖da q ![X,Y] - db q ![X,Y]‖ + ‖da q ![Y,X] - db q ![Y,X]‖ +
          2 * ‖a q ![X] - b q ![X]‖ * ‖a q ![Y]‖ +
          2 * ‖b q ![X]‖ * ‖a q ![Y] - b q ![Y]‖ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro X Y
  rw [actualWeakCurvature_difference_value]
  have hsum := norm_add_le
    ((da q ![X,Y]-db q ![X,Y])-(da q ![Y,X]-db q ![Y,X]) +
      actualCommutator (E.Fiber q) (a q ![X]-b q ![X]) (a q ![Y]))
    (actualCommutator (E.Fiber q) (b q ![X]) (a q ![Y]-b q ![Y]))
  have hsum2 := norm_add_le
    ((da q ![X,Y]-db q ![X,Y])-(da q ![Y,X]-db q ![Y,X]))
    (actualCommutator (E.Fiber q) (a q ![X]-b q ![X]) (a q ![Y]))
  have hderiv := norm_sub_le (da q ![X,Y]-db q ![X,Y])
    (da q ![Y,X]-db q ![Y,X])
  have hleft := norm_actualCommutator_fiber_le_two E J q
    (a q ![X]-b q ![X]) (a q ![Y])
  have hright := norm_actualCommutator_fiber_le_two E J q
    (b q ![X]) (a q ![Y]-b q ![Y])
  linarith

include J in
theorem actualWeakCurvature_difference_value_sq_bound
    (a b : ASDAdjoint.CovariantTensor E 1)
    (da db : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ X Y : TangentSpace (𝓡 4) q,
      ‖actualWeakCurvature E a da Fref q ![X,Y] -
          actualWeakCurvature E b db Fref q ![X,Y]‖^2 ≤
        4 * ‖da q ![X,Y] - db q ![X,Y]‖^2 +
          4 * ‖da q ![Y,X] - db q ![Y,X]‖^2 +
          16 * ‖a q ![X] - b q ![X]‖^2 * ‖a q ![Y]‖^2 +
          16 * ‖b q ![X]‖^2 * ‖a q ![Y] - b q ![Y]‖^2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro X Y
  have h := actualWeakCurvature_difference_norm_bound E J a b da db Fref q X Y
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
  apply hs.trans
  have hfour := four_term_square_bound
    ‖da q ![X,Y] - db q ![X,Y]‖ ‖da q ![Y,X] - db q ![Y,X]‖
    (2 * ‖a q ![X]-b q ![X]‖ * ‖a q ![Y]‖)
    (2 * ‖b q ![X]‖ * ‖a q ![Y]-b q ![Y]‖)
  nlinarith

variable (g : ASDGeometry.Metric G)

/-- The exact original metric norm of the difference of the two actual
curvatures, with the SAME reference curvature on both sides. -/
theorem actualWeakCurvature_difference_nativeCoefficient_sq_bound
    (a b : ASDAdjoint.CovariantTensor E 1)
    (da db : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (fun p => (actualWeakCurvature E a da Fref p -
        actualWeakCurvature E b db Fref p).toContinuousMultilinearMap) q‖^2 ≤
      8 * ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
        (da-db) q‖^2 +
      16 * (‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g a q‖^2 +
        ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g b q‖^2) *
        ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g (a-b) q‖^2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  change ‖CovariantWeakSobolev.weightedTensor AdjointModel g
    KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1)
    (fun p => (actualWeakCurvature E a da Fref p -
      actualWeakCurvature E b db Fref p).toContinuousMultilinearMap) q‖^2 ≤
    8 * ‖CovariantWeakSobolev.weightedTensor AdjointModel g
      KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1) (da-db) q‖^2 +
    16 * (‖CovariantWeakSobolev.weightedTensor AdjointModel g
      KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1) a q‖^2 +
      ‖CovariantWeakSobolev.weightedTensor AdjointModel g
        KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1) b q‖^2) *
      ‖CovariantWeakSobolev.weightedTensor AdjointModel g
        KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1) (a-b) q‖^2
  rw [actualWeightedTwoTensor_norm_sq, actualWeightedTwoTensor_norm_sq,
    actualWeightedOneTensor_norm_sq, actualWeightedOneTensor_norm_sq,
    actualWeightedOneTensor_norm_sq]
  simp only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap,
    ContinuousAlternatingMap.sub_apply, Pi.sub_apply, ContinuousMultilinearMap.sub_apply]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      actualWeakCurvature_difference_value_sq_bound E J a b da db Fref q
        (CovariantSobolev.metricFrame g q i) (CovariantSobolev.metricFrame g q j)))
  apply hsum.trans_eq
  have hswap : (∑ i : Fin 4, ∑ j : Fin 4,
      ‖da q ![CovariantSobolev.metricFrame g q j, CovariantSobolev.metricFrame g q i] -
        db q ![CovariantSobolev.metricFrame g q j, CovariantSobolev.metricFrame g q i]‖^2) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        ‖da q ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q j] -
          db q ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q j]‖^2 :=
    Finset.sum_comm
  have hquad1 : (∑ i : Fin 4, ∑ j : Fin 4,
      16 * ‖a q ![CovariantSobolev.metricFrame g q i] -
        b q ![CovariantSobolev.metricFrame g q i]‖^2 *
        ‖a q ![CovariantSobolev.metricFrame g q j]‖^2) =
      16 * (∑ i : Fin 4, ‖a q ![CovariantSobolev.metricFrame g q i] -
        b q ![CovariantSobolev.metricFrame g q i]‖^2) *
        (∑ j : Fin 4, ‖a q ![CovariantSobolev.metricFrame g q j]‖^2) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hquad2 : (∑ i : Fin 4, ∑ j : Fin 4,
      16 * ‖b q ![CovariantSobolev.metricFrame g q i]‖^2 *
        ‖a q ![CovariantSobolev.metricFrame g q j] -
          b q ![CovariantSobolev.metricFrame g q j]‖^2) =
      16 * (∑ i : Fin 4, ‖b q ![CovariantSobolev.metricFrame g q i]‖^2) *
        (∑ j : Fin 4, ‖a q ![CovariantSobolev.metricFrame g q j] -
          b q ![CovariantSobolev.metricFrame g q j]‖^2) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  simp only [Finset.sum_add_distrib]
  rw [hquad1, hquad2]
  simp only [← Finset.mul_sum, hswap]
  ring

#print axioms actualCommutator_sub_sub
#print axioms actualWeakCurvature_difference_norm_bound
#print axioms actualWeakCurvature_difference_nativeCoefficient_sq_bound

end KnotHolonomy.ContractRevision20261020.NativeCurvatureDifferenceBounds
