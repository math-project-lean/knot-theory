import KnotHolonomy.ContractRevision20261020.NativeMetricWeakCongruence
import KnotHolonomy.ContractRevision20261020.NativeWeakJetClassReconstruction

/-! The canonical actual tensor reconstruction of a maximal weak L² jet
class is itself the SAME original weak jet family. Every component is
reconstructed from the original Lp representative, so its original weighted
coefficient array is exactly that representative at every point. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

section General
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  [MeasurableSpace M] (μ : Measure M) (p k : ℕ)

/-- Every actual weak witness of the same original jet class agrees,
at every order almost everywhere, with the fixed canonical tensor family. -/
theorem nativeJetClassTensorFamily_ae_of_weakJetLpMap
    (A : CovariantDerivative (𝓡 n) F V)
    (W : WeakJetWitness F g A b μ (fun _ => 1) p k)
    (u : JetL2 (n := n) (r := r) μ p k)
    (hmap : weakJetLpMap F g A b μ (fun _ => 1) p k W = u)
    (j : Fin (k + 1)) :
    ∀ᵐ x ∂μ, W.val j x = nativeJetClassTensorFamily F (V := V) g b μ p k u j x := by
  have hmapj : (W.property.2.2 j).toLp (weightedTensor F g b (fun _ => 1) (W.val j)) = u j :=
    congrArg (fun v : JetL2 (n := n) (r := r) μ p k => v j) hmap
  have hW : weightedTensor F g b (fun _ => 1) (W.val j) =ᵐ[μ] u j := by
    rw [← hmapj]
    exact (W.property.2.2 j).coeFn_toLp.symm
  have hL := nativeJetClassTensorFamily_weighted F (V := V) g b μ p k u j
  filter_upwards [hW] with x hx
  exact actualWeightedTensor_pointwise_injective F g b (fun _ => 1) x one_ne_zero
    (W.val j) (nativeJetClassTensorFamily F (V := V) g b μ p k u j)
    (hx.trans (congrFun hL x).symm)

end General

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance nativeMetricCanonicalWeakMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeMetricCanonicalWeakBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : ASDGeometry.Complement G → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 4)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (A : CovariantDerivative (𝓡 4) F V) (p k : ℕ)

/-- The canonical actual family satisfies the literal original weak
relation whenever its SAME jet class lies in the actual maximal weak graph. -/
theorem nativeCanonicalWeakJet_of_mem_maximalWeak
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (u : JetL2 (n := 4) (r := r) μ p k)
    (hu : u ∈ MaximalWeakJetSet F g A b μ (fun _ => 1) p k) :
    IsWeakJet F g A b μ (fun _ => 1) p k
      (nativeJetClassTensorFamily F (V := V) g b μ p k u) := by
  obtain ⟨W, hW⟩ := hu
  exact nativeMetricWeakJet_of_ae G g μ F b A (fun _ => 1) p k hμ W.val
    (nativeJetClassTensorFamily F (V := V) g b μ p k u)
    (nativeJetClassTensorFamily_ae_of_weakJetLpMap F g b μ p k A W u hW) W.property

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
