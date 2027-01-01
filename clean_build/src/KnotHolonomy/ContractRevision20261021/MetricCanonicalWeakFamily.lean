import KnotHolonomy.ContractRevision20261020.NativeMetricWeakCongruence
import KnotHolonomy.ContractRevision20261021.MetricWeakClosedness

/-! The canonical actual tensor reconstruction of a maximal weak L² jet
class is itself the SAME original weak jet family. Every component is
reconstructed from the E21 Lp representative, so its E21 weighted
coefficient array is exactly that representative at every point. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.MetricCanonicalWeakFamily
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.MetricWeakClosedness
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricVolume

section General
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  [MeasurableSpace M] (μ : Measure M) (p k : ℕ)

/-- Every actual weak witness of the same E21 jet class agrees,
at every order almost everywhere, with the fixed canonical tensor family. -/
theorem nativeJetClassTensorFamily_ae_of_weakJetLpMap
    (A : CovariantDerivative (𝓡 n) F V)
    (W : WeakJetWitness F g A b μ (fun _ => 1) p k)
    (u : JetL2 (n := n) (r := r) μ p k)
    (hmap : weakJetLpMap F g A b μ (fun _ => 1) p k W = u)
    (j : Fin (k + 1)) :
    ∀ᵐ x ∂μ, W.val j x = KnotHolonomy.ContractRevision20261021.MetricWeakClosedness.nativeJetClassTensorFamily F (V := V) g b μ p k u j x := by
  have hmapj : (W.property.2.2 j).toLp (weightedTensor F g b (fun _ => 1) (W.val j)) = u j :=
    congrArg (fun v : JetL2 (n := n) (r := r) μ p k => v j) hmap
  have hW : weightedTensor F g b (fun _ => 1) (W.val j) =ᵐ[μ] u j := by
    rw [← hmapj]
    exact (W.property.2.2 j).coeFn_toLp.symm
  have hL := KnotHolonomy.ContractRevision20261021.MetricWeakClosedness.nativeJetClassTensorFamily_weighted F (V := V) g b μ p k u j
  filter_upwards [hW] with x hx
  exact weightedTensor_pointwise_injective F g b (fun _ => 1) x one_ne_zero
    (W.val j) (KnotHolonomy.ContractRevision20261021.MetricWeakClosedness.nativeJetClassTensorFamily F (V := V) g b μ p k u j)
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

/-- One whole actual weak family is transferred at once. No derivative
order is replaced by an unrelated witness. -/
theorem nativeMetricWeakJet_of_ae (weight : ASDGeometry.Complement G → ℝ)
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (J L : WeakJetFamily (n := 4) (V := V) p k)
    (hJL : ∀ j : Fin (k + 1), ∀ᵐ x ∂μ, J j x = L j x)
    (hJ : IsWeakJet F g A b μ weight p k J) :
    IsWeakJet F g A b μ weight p k L := by
  refine ⟨?_, ?_, ?_⟩
  · intro q index out
    exact nativeTensorCoefficient_locallyL2_of_chart_ae F b (J 0) (L 0) q
      ((actual_ae_iff_nativeWeakChart_ae G g μ F (V := V) hμ
        (fun x => J 0 x = L 0 x)).mp (hJL 0) q) index out (hJ.1 q index out)
  · intro j
    exact (KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus.nativeMetricWeakDerivative_congr_ae G g μ F b A hμ
      (J j.castSucc) (L j.castSucc) (J j.succ) (L j.succ)
      (hJL j.castSucc) (hJL j.succ)).mp (hJ.2.1 j)
  · intro j
    have hcoef : weightedTensor F g b weight (J j) =ᵐ[μ]
        weightedTensor F g b weight (L j) := by
      filter_upwards [hJL j] with x hx
      simp only [weightedTensor, weightedTensorCoefficients, metricTensorCoefficient, hx]
    change eLpNorm (weightedTensor F g b weight (L j)) 2 μ < ⊤
    rw [← eLpNorm_congr_ae hcoef]
    exact hJ.2.2 j


/-- The canonical actual family satisfies the literal original weak
relation whenever its SAME jet class lies in the actual maximal weak graph. -/
theorem nativeCanonicalWeakJet_of_mem_maximalWeak
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (u : JetL2 (n := 4) (r := r) μ p k)
    (hu : u ∈ MaximalWeakJetSet F g A b μ (fun _ => 1) p k) :
    IsWeakJet F g A b μ (fun _ => 1) p k
      (KnotHolonomy.ContractRevision20261021.MetricWeakClosedness.nativeJetClassTensorFamily F (V := V) g b μ p k u) := by
  obtain ⟨W, hW⟩ := hu
  exact nativeMetricWeakJet_of_ae G g μ F b A p k (fun _ => 1) hμ W.val
    (KnotHolonomy.ContractRevision20261021.MetricWeakClosedness.nativeJetClassTensorFamily F (V := V) g b μ p k u)
    (nativeJetClassTensorFamily_ae_of_weakJetLpMap F g b μ p k A W u hW) W.property

#print axioms nativeJetClassTensorFamily_ae_of_weakJetLpMap
#print axioms nativeMetricWeakJet_of_ae
#print axioms nativeCanonicalWeakJet_of_mem_maximalWeak

end KnotHolonomy.ContractRevision20261021.MetricCanonicalWeakFamily
