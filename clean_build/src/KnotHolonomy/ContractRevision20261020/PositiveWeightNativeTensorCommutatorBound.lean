import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutator
import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorCoefficientAlgebra

/-!
Uniform product control in the actual original metric coefficient norms,
for arbitrary tensor ranks. Disjoint tensor slots give an exact product of
the two original finite frame sums; the actual SU(2) fiber bracket contributes
the already proved constant two. No chart norm replaces the original norm.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open NativeWeakCurvatureConstruction NativeSharpCommutatorBound NativeMetricCoordinates

def nativeTensorSlotSplit (p r n : ℕ) :
    (Fin (p+r) → Fin n) ≃ (Fin p → Fin n) × (Fin r → Fin n) :=
  ((finSumFinEquiv : Fin p ⊕ Fin r ≃ Fin (p+r)).symm.arrowCongr (Equiv.refl (Fin n))).trans
    (Equiv.sumArrowEquivProdArrow (Fin p) (Fin r) (Fin n))

theorem nativeTensorSlotSplit_left (p r n : ℕ) (v : Fin (p+r) → Fin n) (i : Fin p) :
    (nativeTensorSlotSplit p r n v).1 i = v (Fin.castAdd r i) := rfl

theorem nativeTensorSlotSplit_right (p r n : ℕ) (v : Fin (p+r) → Fin n) (j : Fin r) :
    (nativeTensorSlotSplit p r n v).2 j = v (Fin.natAdd p j) := rfl

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G)

/-- Exact original tensor norms obey the literal bracket product bound,
uniformly in the point and without a rank-dependent loss. -/
theorem nativeTensorCommutator_coefficient_sq_bound {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r)
    (q : ASDGeometry.Complement G) :
    ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeTensorCommutator E a b) q‖^2 ≤
      4 * ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g a q‖^2 *
        ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g b q‖^2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  change ‖CovariantWeakSobolev.weightedTensor AdjointModel g ASDDomains.coefficientBasis
      (fun _ => 1) (nativeTensorCommutator E a b) q‖^2 ≤
    4 * ‖CovariantWeakSobolev.weightedTensor AdjointModel g ASDDomains.coefficientBasis
      (fun _ => 1) a q‖^2 *
      ‖CovariantWeakSobolev.weightedTensor AdjointModel g ASDDomains.coefficientBasis
        (fun _ => 1) b q‖^2
  rw [actualWeightedTensor_norm_sq,actualWeightedTensor_norm_sq,actualWeightedTensor_norm_sq]
  simp only [nativeTensorCommutator_apply]
  calc
    _ ≤ ∑ index : Fin (p+r) → Fin 4,
      4 * ‖a q (fun i => metricFrame g q (index (Fin.castAdd r i)))‖^2 *
        ‖b q (fun j => metricFrame g q (index (Fin.natAdd p j)))‖^2 := by
      apply Finset.sum_le_sum
      intro index hi
      have hn := norm_actualCommutator_fiber_le_two E J q
        (a q (fun i => metricFrame g q (index (Fin.castAdd r i))))
        (b q (fun j => metricFrame g q (index (Fin.natAdd p j))))
      have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn
      nlinarith
    _ = ∑ pair : (Fin p → Fin 4) × (Fin r → Fin 4),
      4 * ‖a q (fun i => metricFrame g q (pair.1 i))‖^2 *
        ‖b q (fun j => metricFrame g q (pair.2 j))‖^2 := by
      apply Fintype.sum_equiv (nativeTensorSlotSplit p r 4)
      intro index
      rfl
    _ = _ := by
      simp only [Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul]

theorem nativeTensorCommutator_coefficient_norm_bound {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r)
    (q : ASDGeometry.Complement G) :
    ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeTensorCommutator E a b) q‖ ≤
      2 * ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g a q‖ *
        ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g b q‖ := by
  have h := nativeTensorCommutator_coefficient_sq_bound E J g a b q
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith

/-- Difference expansion retains both original tensor pairs. -/
theorem nativeTensorCommutator_difference {p r : ℕ}
    (a c : ASDAdjoint.CovariantTensor E p) (b d : ASDAdjoint.CovariantTensor E r) :
    nativeTensorCommutator E a b - nativeTensorCommutator E c d =
      nativeTensorCommutator E (a-c) b + nativeTensorCommutator E c (b-d) := by
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  change commutatorContinuous (E.Fiber q)
      (a q (fun i => v (Fin.castAdd r i))) (b q (fun j => v (Fin.natAdd p j))) -
      commutatorContinuous (E.Fiber q)
      (c q (fun i => v (Fin.castAdd r i))) (d q (fun j => v (Fin.natAdd p j))) =
    commutatorContinuous (E.Fiber q)
      (a q (fun i => v (Fin.castAdd r i)) - c q (fun i => v (Fin.castAdd r i)))
      (b q (fun j => v (Fin.natAdd p j))) +
    commutatorContinuous (E.Fiber q)
      (c q (fun i => v (Fin.castAdd r i)))
      (b q (fun j => v (Fin.natAdd p j)) - d q (fun j => v (Fin.natAdd p j)))
  simp only [map_sub,ContinuousLinearMap.sub_apply]
  abel

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
