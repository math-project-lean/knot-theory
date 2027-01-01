import KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
import KnotHolonomy.ContractRevision20261021.CanonicalMetricMeasurability

/-!
Scalar-only transfer for actual tensors. An equality of pointwise intrinsic
norms may be used inside scalar integrals and pointwise estimates. It is NOT
an equality of old/new vector-valued eLpNorm or MemLp. The new actual adjoint
coefficient measurability is independently derived from smooth local geometry.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.PhysicalNormTransfer
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

section Generic
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

theorem weightedTensor_enorm_eq_original {p : ℕ} (weight : M → ℝ)
    (a : CovariantSobolev.Tensor (n := n) (V := V) p) (q : M) :
    ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      F g b weight a q‖ₑ =
    ‖KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
      F g b weight a q‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm,
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor_norm_eq_original]

end Generic

section ActualAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open ASDSectors
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G) {r : ℕ}
  (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)

theorem actualAdjoint_unweightedTensor_measurable :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    ∀ (p : ℕ) (a : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
      Measurable (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        ASDAdjoint.AdjointModel g b (fun _ => 1) a) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  intro p a ha
  have heq :
      (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        ASDAdjoint.AdjointModel g b (fun _ => 1) a) =
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient
        ASDAdjoint.AdjointModel g b a := by
    funext q
    change (1 : ℝ) •
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient
        ASDAdjoint.AdjointModel g b a q = _
    exact one_smul ℝ _
  rw [heq]
  exact KnotHolonomy.ContractRevision20261021.CanonicalMetricMeasurability.actualAdjoint_metricTensorCoefficient_measurable
    E J b g p a ha

theorem actualAdjoint_unweightedJet_measurable :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    ∀ (A : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)),
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
      ∀ (p : ℕ) (a : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a → ∀ k : ℕ,
        Measurable (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          ASDAdjoint.AdjointModel g A b (fun _ => 1) a k) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro A hA p a ha k
  exact KnotHolonomy.ContractRevision20261021.CanonicalMetricMeasurability.weightedJet_measurable_of_fixed_fiber_gram
    ASDAdjoint.AdjointModel g b A hA
    (KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates.basisFiberGram b)
    (KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates.fixedAdjointFiberGram_constant E J b)
    (fun _ => 1) measurable_const a ha k

end ActualAdjoint

#print axioms weightedTensor_enorm_eq_original
#print axioms actualAdjoint_unweightedTensor_measurable
#print axioms actualAdjoint_unweightedJet_measurable
end KnotHolonomy.ContractRevision20261021.PhysicalNormTransfer
