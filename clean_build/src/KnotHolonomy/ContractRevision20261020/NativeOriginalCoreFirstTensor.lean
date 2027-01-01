import KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalJetConvergence

/-! The reconstructed original first jet is the actual covariant tensor
on every smooth core input. Its original L2 property therefore applies to
the identical tensor used in the geometric Kato and patch estimates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
namespace KnotHolonomy.ContractRevision20261020.NativeFirstJetCurvature
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeMetricCoordinates NativeCovariantCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

theorem nativeActualFirstJetTensor_eq_covariant
    (a : Tensor (n := n) (V := V) 1) (ha : SmoothTensor F a) :
    actualFirstJetTensor F g A b a = nativeCovariantTensor F g A a ha := by
  funext q
  apply tensor_eq_of_metricFrame_eq g q
  intro index
  rw [actualFirstJetTensor_frame]
  exact (nativeCovariantTensor_eq_jetAt_one F g A a ha q _).symm

end KnotHolonomy.ContractRevision20261020.NativeFirstJetCurvature

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCoreFirstTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeFirstJetCurvature NativeOriginalCanonicalJetConvergence

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val) (m : ℕ)
local instance nativeOriginalCoreFirstTensorMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

theorem originalCore_actualCovariantTensor_memLp (hm : 2 ≤ m)
    (a : ASDClosedGraph.ConnectionCore E J atlas g μ Aref Dref m) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    MemLp (ASDDomains.nativeTensorCoefficient E J g
      (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val a.val.val a.val.property.1)) 2 μ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  rw [← nativeActualFirstJetTensor_eq_covariant ASDAdjoint.AdjointModel g Dref.val
    ASDDomains.coefficientBasis a.val.val a.val.property.1]
  exact originalCore_first_coefficient_memLp E J atlas g μ Aref Dref m hm a

end KnotHolonomy.ContractRevision20261020.NativeOriginalCoreFirstTensor
