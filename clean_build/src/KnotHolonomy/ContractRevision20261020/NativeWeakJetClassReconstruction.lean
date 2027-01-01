import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorReconstruction

/-! A fixed original L² jet class determines one explicit family of original
fiber tensors by the already proved metric coefficient reconstruction. This
does not assert a weak derivative relation until that relation is proved.
Every reconstruction identity concerns the same dependent family. -/
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  [MeasurableSpace M] (μ : Measure M) (p k : ℕ)

/-- One explicit family of actual tensors reconstructed from the original
chosen representatives of the original L² jet classes. -/
def nativeJetClassTensorFamily (u : JetL2 (n := n) (r := r) μ p k) :
    WeakJetFamily (n := n) (V := V) p k :=
  fun j x => actualTensorFromMetricCoefficients F (V := V) g b x
    (tensorRank p j.val) (u j x)

/-- The literal weighted array is the original Lp representative at each
point, before passing to an almost-everywhere quotient. -/
theorem nativeJetClassTensorFamily_weighted
    (u : JetL2 (n := n) (r := r) μ p k) (j : Fin (k + 1)) :
    CovariantWeakSobolev.weightedTensor F g b (fun _ => 1)
      (nativeJetClassTensorFamily F (V := V) g b μ p k u j) = u j := by
  funext x
  ext ⟨index, out⟩
  change 1 * metricFiberCoefficient F b x
    (actualTensorFromMetricCoefficients F (V := V) g b x
      (tensorRank p j.val) (u j x)
      (fun s => metricFrame g x (index s))) out = u j x (index, out)
  rw [one_mul, actualTensorFromMetricCoefficients_coefficients]

/-- Global finite energy of every reconstructed order is inherited from
its original Lp class, without any measurable moving-frame assumption. -/
theorem nativeJetClassTensorFamily_memLp
    (u : JetL2 (n := n) (r := r) μ p k) (j : Fin (k + 1)) :
    MemLp (CovariantWeakSobolev.weightedTensor F g b (fun _ => 1)
      (nativeJetClassTensorFamily F (V := V) g b μ p k u j)) 2 μ := by
  rw [nativeJetClassTensorFamily_weighted]
  exact Lp.memLp (u j)

/-- After the original weak derivative relation has been proved for that
same reconstructed family, its literal weakJetLpMap is the original class. -/
theorem nativeJetClassTensorFamily_weakJetLpMap
    (A : CovariantDerivative (𝓡 n) F V)
    (u : JetL2 (n := n) (r := r) μ p k)
    (hJ : IsWeakJet F g A b μ (fun _ => 1) p k
      (nativeJetClassTensorFamily F (V := V) g b μ p k u)) :
    weakJetLpMap F g A b μ (fun _ => 1) p k
      ⟨nativeJetClassTensorFamily F (V := V) g b μ p k u, hJ⟩ = u := by
  apply PiLp.ext
  intro j
  change (hJ.2.2 j).toLp
    (CovariantWeakSobolev.weightedTensor F g b (fun _ => 1)
      (nativeJetClassTensorFamily F (V := V) g b μ p k u j)) = u j
  apply Lp.ext
  filter_upwards [(hJ.2.2 j).coeFn_toLp] with x hx
  exact hx.trans (congrFun (nativeJetClassTensorFamily_weighted F (V := V) g b μ p k u j) x)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
