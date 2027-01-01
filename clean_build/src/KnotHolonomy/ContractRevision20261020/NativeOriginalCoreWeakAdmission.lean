import KnotHolonomy.ContractRevision20261020.NativeSmoothCoreWeakAdmission
import KnotHolonomy.ContractRevision20261020.NativeMetricWeakClosedness
import KnotHolonomy.ContractRevision20261020.NativeMetricWeakUniqueness

/-! Admission and zero-jet faithfulness of the exact ORIGINAL orbifold
completion. Every original core member admits the same native weak tensor
family. The previously proved actual maximal-weak closedness then places
the exact original core closure in that graph. Original weak uniqueness
finally proves the exact ZeroJetFaithfulGoal, without assuming density. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCoreWeakAdmission
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)

/-- Every literal original orbifold core jet belongs to the literal
maximal weak graph, using its actual Dref and coefficient basis. -/
theorem originalOrbifoldCore_jetMap_mem_maximalWeak (degree k : ℕ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    ∀ a : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k,
      ASDDomains.jetMap E J atlas g μ Aref Dref degree k a ∈
        CovariantWeakSobolev.MaximalWeakJetSet ASDAdjoint.AdjointModel g Dref.val
          ASDDomains.coefficientBasis μ (fun _ => 1) degree k := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  intro a
  exact nativeSmoothCore_jetLpMap_mem_maximalWeak ASDAdjoint.AdjointModel
    ASDDomains.coefficientBasis g Dref.val Dref.property.1 μ (fun _ => 1) degree k a.val

/-- The exact original closed orbifold-core carrier is contained in the
actual maximal weak graph. The volume condition is the original one. -/
theorem originalSobolevJetSet_subset_maximalWeak
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree k : ℕ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    ASDDomains.SobolevJetSet E J atlas g μ Aref Dref degree k ⊆
      CovariantWeakSobolev.MaximalWeakJetSet ASDAdjoint.AdjointModel g Dref.val
        ASDDomains.coefficientBasis μ (fun _ => 1) degree k := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  change closure (Set.range (ASDDomains.jetMap E J atlas g μ Aref Dref degree k)) ⊆ _
  apply closure_minimal ?_
    (NativeOriginalWeakClosedness.originalMaximalWeak_closedGraphGoal E J g μ Aref Dref hμ degree k)
  rintro _ ⟨a, rfl⟩
  exact originalOrbifoldCore_jetMap_mem_maximalWeak E J atlas g μ Aref Dref degree k a

/-- Exact original zero-jet faithfulness on the original orbifold-core
closure, after proving its actual weak admission. No identification with
the entire maximal weak domain is used as a premise. -/
theorem originalZeroJetFaithfulGoal
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree k : ℕ) :
    ASDDomains.ZeroJetFaithfulGoal E J atlas g μ Aref Dref degree k := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  change Function.Injective (ASDDomains.zeroJet E J atlas g μ Aref Dref degree k)
  intro a c hzero
  have ha := originalSobolevJetSet_subset_maximalWeak E J atlas g μ Aref Dref hμ degree k a.property
  have hc := originalSobolevJetSet_subset_maximalWeak E J atlas g μ Aref Dref hμ degree k c.property
  have hweak := NativeOriginalWeakUniqueness.originalMaximalWeak_zeroJetUniquenessGoal
    E J g μ Aref Dref hμ degree k
  have heq :
      (⟨a.val, ha⟩ : CovariantWeakSobolev.MaximalWeakSobolev ASDAdjoint.AdjointModel g Dref.val
        ASDDomains.coefficientBasis μ (fun _ => 1) degree k) = ⟨c.val, hc⟩ :=
    hweak ⟨a.val, ha⟩ ⟨c.val, hc⟩ hzero
  apply Subtype.ext
  exact congrArg (fun w : CovariantWeakSobolev.MaximalWeakSobolev ASDAdjoint.AdjointModel g Dref.val
    ASDDomains.coefficientBasis μ (fun _ => 1) degree k => w.val) heq

end KnotHolonomy.ContractRevision20261020.NativeOriginalCoreWeakAdmission
