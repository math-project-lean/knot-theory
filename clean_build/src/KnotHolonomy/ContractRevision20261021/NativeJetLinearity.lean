import KnotHolonomy.ContractRevision20261021.TensorReconstruction
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeJetLinearity

/-! Linearity of actual covariant jets in the E21 Borel metric coordinates.
Only the unchanged native jetAt linearity is reused from the old epoch.
No old vector measurability or old/new Lp-space equivalence is invoked. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261021.NativeJetLinearity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

theorem weightedJet_zero {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)
    (weight : M → ℝ) (p k : ℕ) :
    weightedJet F g A basis weight (0 : Tensor (n := n) (V := V) p) k = 0 := by
  funext q
  apply PiLp.ext
  intro index
  change weight q * metricFiberCoefficient (n := n) F basis q
      (jetAt F g A (0 : Tensor (n := n) (V := V) p) k q
        (fun j => metricFrame F g (V := V) q (index.1 j))) index.2 = 0
  rw [jetAt_zero, metricFiberCoefficient_zero]
  exact mul_zero _

variable {r : ℕ} (basis : Module.Basis (Fin r) ℝ F) (weight : M → ℝ)

theorem weightedJet_add_of_smoothTensor
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    {p : ℕ} (a b : Tensor (n := n) (V := V) p)
    (ha : SmoothTensor F a) (hb : SmoothTensor F b) (k : ℕ) :
    weightedJet F g A basis weight (fun x => a x + b x) k =
      weightedJet F g A basis weight a k + weightedJet F g A basis weight b k := by
  funext q
  apply PiLp.ext
  intro index
  change weight q * metricFiberCoefficient (n := n) F basis q
      (jetAt F g A (fun x => a x + b x) k q (fun j => metricFrame F g (V := V) q (index.1 j))) index.2 =
    weight q * metricFiberCoefficient (n := n) F basis q
      (jetAt F g A a k q (fun j => metricFrame F g (V := V) q (index.1 j))) index.2 +
    weight q * metricFiberCoefficient (n := n) F basis q
      (jetAt F g A b k q (fun j => metricFrame F g (V := V) q (index.1 j))) index.2
  rw [jetAt_add_of_smoothTensor F g A hA a b ha hb, metricFiberCoefficient_add, mul_add]

theorem weightedJet_const_smul_of_smoothTensor
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    {p : ℕ} (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (c : ℝ) (k : ℕ) :
    weightedJet F g A basis weight (fun x => c • a x) k =
      c • weightedJet F g A basis weight a k := by
  funext q
  apply PiLp.ext
  intro index
  change weight q * metricFiberCoefficient (n := n) F basis q
      (jetAt F g A (fun x => c • a x) k q (fun j => metricFrame F g (V := V) q (index.1 j))) index.2 =
    c * (weight q * metricFiberCoefficient (n := n) F basis q
      (jetAt F g A a k q (fun j => metricFrame F g (V := V) q (index.1 j))) index.2)
  rw [jetAt_const_smul_of_smoothTensor F g A hA a ha, metricFiberCoefficient_smul]
  ring


#print axioms weightedJet_zero
#print axioms weightedJet_add_of_smoothTensor
#print axioms weightedJet_const_smul_of_smoothTensor
end KnotHolonomy.ContractRevision20261021.NativeJetLinearity
