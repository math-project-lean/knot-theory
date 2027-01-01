import KnotHolonomy.ContractRevision20261021.TensorReconstruction
import KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission
import KnotHolonomy.ContractRevision20261020.NativeFirstJetCurvature

/-!
SOURCE-ONLY E21 DRAFT. Pointwise convergence can be compared in the two
actual orthonormal frames by the scalar norm of the SAME tensor difference.
This statement is at one fixed point; it asserts NO old coefficient
measurability, old MemLp, old/new eLpNorm equality or old completion map.
The first jet identity uses the SAME genuine native smooth tensor.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.PointwiseFrameTransfer
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)

/-- Purely pointwise transfer, used only AFTER extracting subsequences using
the measurable E21 coefficients. No measure occurs in this theorem. -/
theorem weightedTensor_tendsto_original {ι : Type*} {l : Filter ι} {p : ℕ}
    (weight : M → ℝ) (a : ι → Tensor (n := n) (V := V) p)
    (b : Tensor (n := n) (V := V) p) (q : M)
    (h : Tendsto (fun i => weightedTensor F g basis weight (a i) q) l
      (𝓝 (weightedTensor F g basis weight b q))) :
    Tendsto (fun i =>
      KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
        F g basis weight (a i) q) l
      (𝓝 (KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
        F g basis weight b q)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hn := tendsto_iff_norm_sub_tendsto_zero.mp h
  simpa only [weightedTensor_sub_norm_eq_original] using hn

theorem weightedTensor_tendsto_zero_original {ι : Type*} {l : Filter ι} {p : ℕ}
    (weight : M → ℝ) (a : ι → Tensor (n := n) (V := V) p) (q : M)
    (h : Tendsto (fun i => weightedTensor F g basis weight (a i) q) l (𝓝 0)) :
    Tendsto (fun i =>
      KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
        F g basis weight (a i) q) l (𝓝 0) := by
  have h' : Tendsto (fun i => weightedTensor F g basis weight (a i) q) l
      (𝓝 (weightedTensor F g basis weight (0 : Tensor (n := n) (V := V) p) q)) := by
    simpa only [weightedTensor_zero, Pi.zero_apply] using h
  have old := weightedTensor_tendsto_original F g basis weight a 0 q h'
  simpa only [KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates.actualWeightedTensor_zero,
    Pi.zero_apply] using old

variable [T2Space M] (A : CovariantDerivative (𝓡 n) F V)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)

/-- The old reconstruction and the genuine native smooth tensor agree on
every actual vector. This does not compare their coefficient measurability. -/
theorem actualFirstJetTensor_eq_nativeSmoothTensor
    (a : Tensor (n := n) (V := V) 1) (ha : SmoothTensor F a) :
    KnotHolonomy.ContractRevision20261020.NativeFirstJetCurvature.actualFirstJetTensor
      F g A basis a = (nativeSmoothTensorJet F basis g A hA a ha 1).val := by
  funext q
  apply KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates.tensor_eq_of_metricFrame_eq g q
  intro index
  rw [KnotHolonomy.ContractRevision20261020.NativeFirstJetCurvature.actualFirstJetTensor_frame]
  have hj := nativeSmoothTensorJet_eq_jetAt F basis g A hA a ha 1 q
  dsimp only [tensorRank] at hj
  exact (hj (fun j =>
    KnotHolonomy.FullContracts20261013.CovariantSobolev.metricFrame g q (index j))).symm

include hA in
/-- The SAME actual first tensor now has exactly the E21 first jet array. -/
theorem actualFirstJetTensor_new_weighted
    (a : Tensor (n := n) (V := V) 1) (ha : SmoothTensor F a) :
    weightedTensor F g basis (fun _ => 1)
      (KnotHolonomy.ContractRevision20261020.NativeFirstJetCurvature.actualFirstJetTensor
        F g A basis a) = weightedJet F g A basis (fun _ => 1) a 1 := by
  rw [actualFirstJetTensor_eq_nativeSmoothTensor F g basis A hA a ha]
  exact KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission.nativeSmoothTensorJet_weighted_eq
    F basis g A hA a ha (fun _ => 1) 1

#print axioms weightedTensor_tendsto_original
#print axioms weightedTensor_tendsto_zero_original
#print axioms actualFirstJetTensor_eq_nativeSmoothTensor
#print axioms actualFirstJetTensor_new_weighted
end KnotHolonomy.ContractRevision20261021.PointwiseFrameTransfer
