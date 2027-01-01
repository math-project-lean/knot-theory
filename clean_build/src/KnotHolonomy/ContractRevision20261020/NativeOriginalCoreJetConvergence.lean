import KnotHolonomy.ContractRevision20261020.NativeCoreJetConvergence

/-! The exact sequence bridge for the ORIGINAL orbifold core and its
ORIGINAL jet map. The one limiting jet class supplies the same canonical
actual tensor family at all orders. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCoreJetConvergence
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open CovariantSobolev CovariantWeakSobolev NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
  (degree k : ℕ)

theorem originalCore_nativeTensor_tendsto
    (sequence : ℕ → ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k)
    (u : ASDDomains.JetSpace μ degree k)
    (hconv : Tendsto (fun N => ASDDomains.jetMap E J atlas g μ Aref Dref degree k (sequence N))
      atTop (𝓝 u)) (j : Fin (k + 1)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    Tendsto (fun N => eLpNorm
      (weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis (fun _ => 1)
        (nativeSmoothTensorJet ASDAdjoint.AdjointModel ASDDomains.coefficientBasis g Dref.val
          Dref.property.1 (sequence N).val.val (sequence N).val.property.1 j.val).val -
        weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis (fun _ => 1)
          (nativeJetClassTensorFamily ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E)
            g ASDDomains.coefficientBasis μ degree k u j)) 2 μ) atTop (𝓝 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact nativeCoreJet_nativeTensor_tendsto ASDAdjoint.AdjointModel g Dref.val
    ASDDomains.coefficientBasis μ degree k Dref.property.1 (fun N => (sequence N).val) u hconv j

theorem originalCore_firstTensor_tendsto (hk : 0 < k)
    (sequence : ℕ → ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k)
    (u : ASDDomains.JetSpace μ degree k)
    (hconv : Tendsto (fun N => ASDDomains.jetMap E J atlas g μ Aref Dref degree k (sequence N))
      atTop (𝓝 u)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    Tendsto (fun N => eLpNorm
      (weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis (fun _ => 1)
        (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val
          (sequence N).val.val (sequence N).val.property.1) -
        weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis (p := degree + 1) (fun _ => 1)
          (nativeJetClassTensorFamily ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E)
            g ASDDomains.coefficientBasis μ degree k u ⟨1, Nat.succ_lt_succ hk⟩)) 2 μ)
      atTop (𝓝 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact nativeCoreJet_firstTensor_tendsto ASDAdjoint.AdjointModel g Dref.val
    ASDDomains.coefficientBasis μ degree k Dref.property.1 hk (fun N => (sequence N).val) u hconv

end KnotHolonomy.ContractRevision20261020.NativeOriginalCoreJetConvergence
