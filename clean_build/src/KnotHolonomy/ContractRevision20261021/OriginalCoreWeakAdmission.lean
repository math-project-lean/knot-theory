import KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission
import KnotHolonomy.ContractRevision20261021.MetricWeakClosedness
import KnotHolonomy.ContractRevision20261021.MetricWeakUniqueness
import KnotHolonomy.ContractRevision20261021.ASDDomains

/-! The E21 orbifold-smooth core closure has actual local weak derivatives
and a faithful physical zero jet. All scalar weights in this carrier are one,
as prescribed by the original physical rescaling convention. The proof keeps
one actual tensor family for all orders and uses the original native connection.
It does not assume or prove the reverse maximal-weak density assertion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.OriginalCoreWeakAdmission
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)

/-- Every literal E21 orbifold core jet belongs to the literal
maximal weak graph, using its actual Dref and coefficient basis. -/
theorem originalOrbifoldCore_jetMap_mem_maximalWeak (degree k : ℕ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    ∀ a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k,
      KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap E J atlas g μ Aref Dref degree k a ∈
        KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.MaximalWeakJetSet ASDAdjoint.AdjointModel g Dref.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis μ (fun _ => 1) degree k := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  intro a
  exact nativeSmoothCore_jetLpMap_mem_maximalWeak ASDAdjoint.AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis g Dref.val Dref.property.1 μ (fun _ => 1) degree k a.val

/-- The exact E21 closed orbifold-core carrier is contained in the
actual maximal weak graph. The volume condition is the unchanged original one. -/
theorem originalSobolevJetSet_subset_maximalWeak
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree k : ℕ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    KnotHolonomy.ContractRevision20261021.ASDDomains.SobolevJetSet E J atlas g μ Aref Dref degree k ⊆
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.MaximalWeakJetSet ASDAdjoint.AdjointModel g Dref.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis μ (fun _ => 1) degree k := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  change closure (Set.range (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap E J atlas g μ Aref Dref degree k)) ⊆ _
  apply closure_minimal ?_
    (KnotHolonomy.ContractRevision20261021.MetricWeakClosedness.nativeAdjointMaximalWeak_closedGraphGoal
      G g μ E J hμ KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      degree k Dref.val Dref.property.1)
  rintro _ ⟨a, rfl⟩
  exact originalOrbifoldCore_jetMap_mem_maximalWeak E J atlas g μ Aref Dref degree k a

/-- Exact E21 zero-jet faithfulness on the E21 orbifold-core
closure, after proving its actual weak admission. No identification with
the entire maximal weak domain is used as a premise. -/
theorem originalZeroJetFaithfulGoal
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree k : ℕ) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.ZeroJetFaithfulGoal E J atlas g μ Aref Dref degree k := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  change Function.Injective (KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g μ Aref Dref degree k)
  intro a c hzero
  have ha := originalSobolevJetSet_subset_maximalWeak E J atlas g μ Aref Dref hμ degree k a.property
  have hc := originalSobolevJetSet_subset_maximalWeak E J atlas g μ Aref Dref hμ degree k c.property
  have hweak := KnotHolonomy.ContractRevision20261021.MetricWeakUniqueness.nativeMaximalWeak_zeroJetUniquenessGoal
    G g μ ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    Dref.val (fun _ => 1) degree k hμ Dref.property.1 (fun _ => one_ne_zero)
  have heq :
      (⟨a.val, ha⟩ : KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.MaximalWeakSobolev ASDAdjoint.AdjointModel g Dref.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis μ (fun _ => 1) degree k) = ⟨c.val, hc⟩ :=
    hweak ⟨a.val, ha⟩ ⟨c.val, hc⟩ hzero
  apply Subtype.ext
  exact congrArg (fun w : KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.MaximalWeakSobolev ASDAdjoint.AdjointModel g Dref.val
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis μ (fun _ => 1) degree k => w.val) heq

#print axioms originalOrbifoldCore_jetMap_mem_maximalWeak
#print axioms originalSobolevJetSet_subset_maximalWeak
#print axioms originalZeroJetFaithfulGoal

end KnotHolonomy.ContractRevision20261021.OriginalCoreWeakAdmission
