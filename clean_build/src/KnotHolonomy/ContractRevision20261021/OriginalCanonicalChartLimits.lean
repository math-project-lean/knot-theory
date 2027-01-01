import KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
SOURCE CANDIDATE. ONE actual original E21 core sequence has the SAME
canonical weak family as every ordinary compact-chart scalar L2 limit.
The global Lp expressions use only the new coefficients. Fixed-chart
measurability and estimates come from the separately adopted actual local
weak-limit proof. There is no old-vector admission or reverse density.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission
open KnotHolonomy.ContractRevision20261021.MetricWeakClosedness
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
  (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree k : ℕ)

theorem originalSobolev_core_sequence
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref Dref degree k) :
    ∃ a : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k,
      Tendsto (fun N => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
        E J atlas g μ Aref Dref degree k (a N)) atTop (𝓝 u.val) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have hu : u.val ∈ closure (range (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      E J atlas g μ Aref Dref degree k)) := u.property
  obtain ⟨s, hs, hconv⟩ := mem_closure_iff_seq_limit.mp hu
  choose a ha using hs
  exact ⟨a, hconv.congr (fun N => (ha N).symm)⟩

theorem originalCore_canonical_weightedTensor_L2_tendsto
    (sequence : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      E J atlas g μ Aref Dref degree k)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
    (hconv : Tendsto (fun N => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      E J atlas g μ Aref Dref degree k (sequence N)) atTop (𝓝 u.val)) (j : Fin (k + 1)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u;
    Tendsto (fun N => eLpNorm
      (weightedTensor ASDAdjoint.AdjointModel g KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1)
        (nativeSmoothTensorJet ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          g Dref.val Dref.property.1 (sequence N).val.val (sequence N).val.property.1 j.val).val -
        weightedTensor ASDAdjoint.AdjointModel g KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) (W.val j)) 2 μ) atTop (𝓝 0) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  have hj := ((PiLp.continuous_apply 2 _ j).tendsto u.val).comp hconv
  have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
    (fun N => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      E J atlas g μ Aref Dref degree k (sequence N) j) (u.val j)).mp hj
  have hnew : Tendsto (fun N => eLpNorm
      (weightedJet ASDAdjoint.AdjointModel g Dref.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (sequence N).val.val j.val -
        (u.val j : ASDGeometry.Complement G → _)) 2 μ) atTop (𝓝 0) := by
    apply hl.congr
    intro N
    apply eLpNorm_congr_ae
    exact ((sequence N).val.property.2 j).coeFn_toLp.sub Filter.EventuallyEq.rfl
  simpa only [KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission.nativeSmoothTensorJet_weighted_eq,
    KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily.originalSobolev_canonicalWeakWitness_weighted] using hnew

theorem originalCore_canonical_coefficient_L2_tendsto
    (sequence : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      E J atlas g μ Aref Dref degree k)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
    (hconv : Tendsto (fun N => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      E J atlas g μ Aref Dref degree k (sequence N)) atTop (𝓝 u.val)) (j : Fin (k + 1)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u;
    ∀ q index out (C : Set (Model 4)), IsCompact C →
      C ⊆ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      Tendsto (fun N => eLpNorm
        (tensorCoefficient ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (nativeSmoothTensorJet ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
            g Dref.val Dref.property.1 (sequence N).val.val (sequence N).val.property.1 j.val).val q index out -
          tensorCoefficient ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
            (W.val j) q index out) 2 (volume.restrict C)) atTop (𝓝 0) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
  let T (N : ℕ) := nativeSmoothTensorJet ASDAdjoint.AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis g Dref.val
    Dref.property.1 (sequence N).val.val (sequence N).val.property.1 j.val
  have hseq N : MemLp (weightedTensor ASDAdjoint.AdjointModel g
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (T N).val) 2 μ := by
    rw [KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission.nativeSmoothTensorJet_weighted_eq]
    exact (sequence N).val.property.2 j
  have hlimit : MemLp (weightedTensor ASDAdjoint.AdjointModel g
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (W.val j)) 2 μ :=
    W.property.2.2 j
  exact KnotHolonomy.ContractRevision20261021.MetricWeakClosedness.nativeAdjointChartCoefficient_tendsto_of_weightedTensor G g μ E J hμ
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (fun N => (T N).val) (W.val j)
    (fun N q index out => nativeSmoothTensorCoefficient_locallyL2
      ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (T N).val (T N).property q index out)
    hseq hlimit (originalCore_canonical_weightedTensor_L2_tendsto
      E J atlas g μ Aref Dref hμ degree k sequence u hconv j)

#print axioms originalSobolev_core_sequence
#print axioms originalCore_canonical_weightedTensor_L2_tendsto
#print axioms originalCore_canonical_coefficient_L2_tendsto
end KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartSobolev
