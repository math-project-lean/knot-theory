import KnotHolonomy.ContractRevision20261020.NativeAdjointLocalL2Limits
import KnotHolonomy.ContractRevision20261020.NativeWeakJetLimits
import KnotHolonomy.ContractRevision20261020.NativeWeakJetClassReconstruction
import Mathlib.Topology.Sequences

/-! Closedness of the ORIGINAL maximal weak covariant jet graph for the
actual adjoint bundle and actual Riemannian volume. A convergent original
JetL2 sequence is reconstructed as one fixed family of actual tensors. The
original weak identities of that same family are proved by local L² limits,
and its literal weakJetLpMap is proved equal to the given original limit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020
namespace NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open CovariantSobolev CovariantWeakSobolev

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance nativeMetricWeakClosednessMeasurable : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance nativeMetricWeakClosednessBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- Exact original maximal-weak closedness for the actual adjoint geometry.
Neither local limit regularity nor an alternative graph closure is supplied
as an assumption: both the witness and every weak identity are constructed. -/
theorem nativeAdjointMaximalWeak_closedGraphGoal
    (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) (p k : ℕ) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ A : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E),
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
      ClosedGraphGoal ASDAdjoint.AdjointModel g A b μ (fun _ => 1) p k := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A hA
  change IsClosed (Set.range (weakJetLpMap ASDAdjoint.AdjointModel g A b μ (fun _ => 1) p k))
  apply IsSeqClosed.isClosed
  intro sequence limit hsequence hconv
  choose sequenceWitness hsequenceWitness using hsequence
  let L : WeakJetFamily (n := 4) (V := ASDAdjoint.Fiber E) p k :=
    nativeJetClassTensorFamily ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) g b μ p k limit
  have hLweighted (j : Fin (k + 1)) :
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) (L j) = limit j :=
    nativeJetClassTensorFamily_weighted ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E)
      g b μ p k limit j
  have hLmem (j : Fin (k + 1)) :
      MemLp (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) (L j)) 2 μ :=
    nativeJetClassTensorFamily_memLp ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E)
      g b μ p k limit j
  have hsequenceRep (N : ℕ) (j : Fin (k + 1)) :
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
        ((sequenceWitness N).val j) =ᵐ[μ] sequence N j := by
    have he : ((sequenceWitness N).property.2.2 j).toLp
        (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
          ((sequenceWitness N).val j)) = sequence N j :=
      congrArg (fun v : JetL2 (n := 4) (r := r) μ p k => v j) (hsequenceWitness N)
    rw [← he]
    exact ((sequenceWitness N).property.2.2 j).coeFn_toLp.symm
  have hweightedConv (j : Fin (k + 1)) :
      Tendsto (fun N => eLpNorm
        (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
          ((sequenceWitness N).val j) -
          CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) (L j))
        2 μ) atTop (𝓝 0) := by
    have hcoordinate : Tendsto (fun N => sequence N j) atTop (𝓝 (limit j)) :=
      ((PiLp.continuous_apply 2
        (fun s : Fin (k + 1) => Lp (JetValue (n := 4) (r := r) p s.val) 2 μ) j).tendsto limit).comp hconv
    have hnorm := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun N => sequence N j) (limit j)).mp hcoordinate
    have hlimitRep :
        CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) (L j) =ᵐ[μ]
          limit j := Eventually.of_forall (congrFun (hLweighted j))
    exact hnorm.congr' (Eventually.of_forall (fun N =>
      (eLpNorm_congr_ae ((hsequenceRep N j).sub hlimitRep)).symm))
  have hlocal (j : Fin (k + 1)) (q : ASDGeometry.Complement G)
      (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin r)
      (C : Set (Model 4)) (hC : IsCompact C)
      (hCU : C ⊆ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q) :
      Tendsto (fun N => eLpNorm
        (tensorCoefficient ASDAdjoint.AdjointModel b ((sequenceWitness N).val j) q index out -
          tensorCoefficient ASDAdjoint.AdjointModel b (L j) q index out)
        2 (volume.restrict C)) atTop (𝓝 0) :=
    nativeAdjointChartCoefficient_tendsto_of_weightedTensor G g μ E J hμ b
      (fun N => (sequenceWitness N).val j) (L j)
      (fun N => nativeWeakJet_locallyL2 ASDAdjoint.AdjointModel b g A μ (fun _ => 1) p k
        (sequenceWitness N).val (sequenceWitness N).property j)
      (fun N => (sequenceWitness N).property.2.2 j) (hLmem j) (hweightedConv j)
      q index out C hC hCU
  have hL : IsWeakJet ASDAdjoint.AdjointModel g A b μ (fun _ => 1) p k L :=
    nativeWeakJet_of_localL2_limits ASDAdjoint.AdjointModel b g A μ (fun _ => 1) p k hA
      (fun N => (sequenceWitness N).val) L (fun N => (sequenceWitness N).property) hlocal hLmem
  exact ⟨⟨L, hL⟩, nativeJetClassTensorFamily_weakJetLpMap ASDAdjoint.AdjointModel
    (V := ASDAdjoint.Fiber E) g b μ p k A limit hL⟩

end NativeCovariantCalculus

namespace NativeOriginalWeakClosedness
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)

/-- The original connection Dref supplies the smoothness needed for the
exact original ClosedGraphGoal with the original coefficient basis. -/
theorem originalMaximalWeak_closedGraphGoal
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree k : ℕ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    CovariantWeakSobolev.ClosedGraphGoal ASDAdjoint.AdjointModel g Dref.val
      ASDDomains.coefficientBasis μ (fun _ => 1) degree k := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact NativeCovariantCalculus.nativeAdjointMaximalWeak_closedGraphGoal G g μ E J hμ
    ASDDomains.coefficientBasis degree k Dref.val Dref.property.1

end NativeOriginalWeakClosedness
end KnotHolonomy.ContractRevision20261020
