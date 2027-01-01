import KnotHolonomy.ContractRevision20261020.NativeCanonicalSolutionCurvature
import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreGraphSequence

/-! Exact coefficient identities for the fixed physical zero tensor and
the fixed canonical first tensor used in actual solution curvature. The
original core sequence converges to these SAME coefficients in original L2. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalJetConvergence
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeFirstJetCurvature NativeOriginalCoreGraphSequence
open NativeOriginalSolutionCurvature NativeCanonicalSolutionCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val) (m : ℕ)

local instance nativeOriginalCanonicalJetMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

theorem originalPhysicalRepresentative_coefficient_eq_zeroJet
    (u : ASDClosedGraph.OriginalConfiguration E J atlas g μ Aref Dref m) :
    ASDDomains.nativeTensorCoefficient E J g
      (originalPhysicalRepresentative E J atlas g μ Aref Dref m u) =
      (u.val 0 : ASDGeometry.Complement G → _) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact nativeJetClassTensorFamily_weighted ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E)
    g ASDDomains.coefficientBasis μ 1 (m-1) u.val 0

theorem originalCore_zero_coefficient_memLp
    (a : ASDClosedGraph.ConnectionCore E J atlas g μ Aref Dref m) :
    MemLp (ASDDomains.nativeTensorCoefficient E J g a.val.val) 2 μ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  rw [← nativeWeightedJet_order_zero E J g Aref Dref a.val.val]
  exact a.val.property.2 0

variable (hμ : ASDGeometry.MetricVolumeCondition G g μ) (hm : 2 ≤ m)

include hm in
theorem originalCore_first_coefficient_memLp
    (a : ASDClosedGraph.ConnectionCore E J atlas g μ Aref Dref m) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    MemLp (ASDDomains.nativeTensorCoefficient E J g
      (actualFirstJetTensor ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
        a.val.val)) 2 μ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  change MemLp (weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis (fun _ => 1)
    (actualFirstJetTensor ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
      a.val.val)) 2 μ
  rw [actualFirstJetTensor_weighted]
  exact a.val.property.2 ⟨1, by omega⟩

theorem canonicalOriginalFirst_coefficient_memLp
    (u : ASDClosedGraph.OriginalConfiguration E J atlas g μ Aref Dref m) :
    MemLp (ASDDomains.nativeTensorCoefficient E J g
      (canonicalOriginalFirstTensor E J atlas g μ Aref Dref hμ m hm u)) 2 μ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  change MemLp (weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis (fun _ => 1)
    (canonicalOriginalFirstTensor E J atlas g μ Aref Dref hμ m hm u)) 2 μ
  rw [canonicalOriginalFirstTensor_weighted]
  exact Lp.memLp (u.val ⟨1, by omega⟩)

theorem originalCore_first_L2_canonical_tendsto
    (a : ℕ → ASDClosedGraph.ConnectionCore E J atlas g μ Aref Dref m)
    (u : ASDClosedGraph.OriginalConfiguration E J atlas g μ Aref Dref m)
    (hconv : Tendsto (fun N => ASDDomains.jetMap E J atlas g μ Aref.val.val Dref 1 (m-1) (a N))
      atTop (𝓝 u.val)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    Tendsto (fun N => eLpNorm
      (ASDDomains.nativeTensorCoefficient E J g
        (actualFirstJetTensor ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
          (a N).val.val) -
        ASDDomains.nativeTensorCoefficient E J g
          (canonicalOriginalFirstTensor E J atlas g μ Aref Dref hμ m hm u)) 2 μ)
      atTop (𝓝 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  change Tendsto (fun N => eLpNorm
    (weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis (fun _ => 1)
      (actualFirstJetTensor ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
        (a N).val.val) -
      weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis (fun _ => 1)
        (canonicalOriginalFirstTensor E J atlas g μ Aref Dref hμ m hm u)) 2 μ)
    atTop (𝓝 0)
  simp_rw [actualFirstJetTensor_weighted, canonicalOriginalFirstTensor_weighted]
  exact originalCoreJet_coefficient_tendsto E J atlas g μ Aref Dref 1 (m-1) a u.val hconv
    ⟨1, by omega⟩

end KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalJetConvergence
