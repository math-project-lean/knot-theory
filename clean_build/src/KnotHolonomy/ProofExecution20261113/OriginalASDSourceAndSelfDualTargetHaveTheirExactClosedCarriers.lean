import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

noncomputable section
open Set MeasureTheory Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSourceAndSelfDualTargetHaveTheirExactClosedCarriers
universe u

def ExpectedOriginalASDSourceAndSelfDualTargetHaveTheirExactClosedCarriers : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let A := S.reference
    let D := S.nativeAdjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    (∀ m : ℕ,
      let XT := ASDLinearization.SourceSpace μ m
      let YT := ASDLinearization.TargetSpace μ m
      ∃ (CX : Submodule ℝ XT) (CY : Submodule ℝ YT),
        (CX : Set XT) =
          Set.range (ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 m) ∧
        (CY : Set YT) = ASDLinearization.TargetCoreSet E J S.atlas g μ A D m ∧
        let SX := CX.topologicalClosure
        let TY := CY.topologicalClosure
        (SX : Set XT) = ASDLinearization.SourceSet E J S.atlas g μ A D m ∧
        (TY : Set YT) = ASDLinearization.TargetSet E J S.atlas g μ A D m ∧
        IsClosed (SX : Set XT) ∧ IsClosed (TY : Set YT) ∧
        CompleteSpace SX ∧ CompleteSpace TY ∧
        (∀ (SX' : Submodule ℝ XT) (TY' : Submodule ℝ YT),
          (SX' : Set XT) = ASDLinearization.SourceSet E J S.atlas g μ A D m →
          (TY' : Set YT) = ASDLinearization.TargetSet E J S.atlas g μ A D m →
          SX' = SX ∧ TY' = TY)) ∧
    (∀ (m k : ℕ) (_hk : 1 ≤ k), k < m →
      ∃ SXk : Submodule ℝ (ASDLinearization.SourceSpace μ k),
        (SXk : Set (ASDLinearization.SourceSpace μ k)) =
          ASDLinearization.SourceSet E J S.atlas g μ A D k ∧
        (0 : ASDLinearization.TargetSpace μ (k+1)) ∈
          ASDLinearization.TargetSet E J S.atlas g μ A D (k+1))

set_option synthInstance.maxHeartbeats 300000
open scoped BigOperators
open KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private core_add core_smul jetMap_add jetMap_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

section TargetCore

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- Additivity of the original Hodge formula, with its actual metric and orientation. -/
private theorem actual_hodge_at_add (S : ASDSetup.Raw.{u} disk ν omega)
    (q : ASDGeometry.Complement S.completion) (F H : ASDClosedGraph.TwoForm S.bundle) :
    ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q + H q) =
      ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q) +
      ASDGeometry.hodgeAt S.completion S.metricData.metric q (H q) := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smulRight_apply, ContinuousAlternatingMap.add_apply, smul_add,
    Finset.sum_add_distrib]

/-- Real homogeneity of the same finite Hodge sum. -/
private theorem actual_hodge_at_smul (S : ASDSetup.Raw.{u} disk ν omega)
    (q : ASDGeometry.Complement S.completion) (c : ℝ) (F : ASDClosedGraph.TwoForm S.bundle) :
    ASDGeometry.hodgeAt S.completion S.metricData.metric q (c • F q) =
      c • ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q) := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smulRight_apply, ContinuousAlternatingMap.smul_apply, Finset.smul_sum,
    smul_smul, mul_assoc, mul_comm]

/-- The original scalar and self-dual two-form core with its literal jet carrier. -/
private def actual_target_core (S : ASDSetup.Raw.{u} disk ν omega) (m : ℕ) :
    Submodule ℝ (ASDLinearization.TargetSpace S.measure m) := by
  let G := S.completion
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  let A := S.reference
  let D := S.nativeAdjoint
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  refine { carrier := ASDLinearization.TargetCoreSet E J S.atlas g μ A D m
           zero_mem' := ?zero
           add_mem' := ?add
           smul_mem' := ?smul }
  case zero =>
    obtain ⟨b0, _⟩ := jetRange_zero E J S.atlas g μ A.val.val D 0 (m - 1)
    obtain ⟨b2, _⟩ := jetRange_zero E J S.atlas g μ A.val.val D 2 (m - 1)
    refine ⟨core_smul E J S.atlas g μ A.val.val D 0 (m - 1) 0 b0,
      core_smul E J S.atlas g μ A.val.val D 2 (m - 1) 0 b2,
      (0 : ASDClosedGraph.TwoForm E), ?_, ?_⟩
    · simp only [jetMap_smul, zero_smul]
      rfl
    · intro q
      constructor
      · apply ContinuousMultilinearMap.ext
        intro v
        change (0 : ℝ) • b2.val.val q v = 0
        exact zero_smul ℝ _
      · apply ContinuousAlternatingMap.ext
        intro v
        simp only [Pi.zero_apply, ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient,
          ContinuousAlternatingMap.coe_zero, ContinuousAlternatingMap.sum_apply,
          ContinuousAlternatingMap.smulRight_apply, smul_zero, Finset.sum_const_zero]
  case add =>
    intro x y hx hy
    obtain ⟨a0, a2, F, hx, ha⟩ := hx
    obtain ⟨b0, b2, H, hy, hb⟩ := hy
    refine ⟨core_add E J S.atlas g μ A.val.val D 0 (m - 1) a0 b0,
      core_add E J S.atlas g μ A.val.val D 2 (m - 1) a2 b2, F + H, ?_, ?_⟩
    · simp only [hx, hy, jetMap_add, ← WithLp.toLp_add, Prod.mk_add_mk]
    · intro q
      constructor
      · simp only [core_add, Pi.add_apply, (ha q).1, (hb q).1,
          ContinuousAlternatingMap.toContinuousMultilinearMap_add]
      · rw [Pi.add_apply, actual_hodge_at_add S q F H, (ha q).2, (hb q).2]
  case smul =>
    intro c x hx
    obtain ⟨b0, b2, F, hx, hb⟩ := hx
    refine ⟨core_smul E J S.atlas g μ A.val.val D 0 (m - 1) c b0,
      core_smul E J S.atlas g μ A.val.val D 2 (m - 1) c b2, c • F, ?_, ?_⟩
    · simp only [hx, jetMap_smul, ← WithLp.toLp_smul, Prod.smul_mk]
    · intro q
      constructor
      · simp only [core_smul, Pi.smul_apply, (hb q).1,
          ContinuousAlternatingMap.toContinuousMultilinearMap_smul]
      · rw [Pi.smul_apply, actual_hodge_at_smul S q c F, (hb q).2]

end TargetCore

/-- The actual completed source and self-dual target retain their exact carriers. -/
theorem the_original_asd_source_and_self_dual_target_have_their_exact_closed_carriers :
    ExpectedOriginalASDSourceAndSelfDualTargetHaveTheirExactClosedCarriers.{u} := by
  intro K disk ν omega S
  let G := S.completion
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  let A := S.reference
  let D := S.nativeAdjoint
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  have sourceClosedCarrier (j : ℕ) :
      ((coreJetSubmodule E J S.atlas g μ A.val.val D 1 j).topologicalClosure :
          Set (ASDLinearization.SourceSpace μ j)) =
        ASDLinearization.SourceSet E J S.atlas g μ A D j :=
    sobolevSubmodule_carrier E J S.atlas g μ A.val.val D 1 j
  constructor
  · intro m
    let CX := coreJetSubmodule E J S.atlas g μ A.val.val D 1 m
    let CY := actual_target_core S m
    have hCX : (CX : Set (ASDLinearization.SourceSpace μ m)) =
        Set.range (ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 m) :=
      coreJetSubmodule_carrier E J S.atlas g μ A.val.val D 1 m
    have hCY : (CY : Set (ASDLinearization.TargetSpace μ m)) =
        ASDLinearization.TargetCoreSet E J S.atlas g μ A D m := rfl
    have hX : (CX.topologicalClosure : Set (ASDLinearization.SourceSpace μ m)) =
        ASDLinearization.SourceSet E J S.atlas g μ A D m := sourceClosedCarrier m
    have hY : (CY.topologicalClosure : Set (ASDLinearization.TargetSpace μ m)) =
        ASDLinearization.TargetSet E J S.atlas g μ A D m := by
      rw [Submodule.topologicalClosure_coe, hCY]
      rfl
    have hclosedX := CX.isClosed_topologicalClosure
    have hclosedY := CY.isClosed_topologicalClosure
    refine ⟨CX, CY, hCX, hCY, hX, hY, hclosedX, hclosedY,
      hclosedX.isComplete.completeSpace_coe, hclosedY.isComplete.completeSpace_coe, ?_⟩
    intro SX' TY' hSX' hTY'
    exact ⟨SetLike.coe_injective (hSX'.trans hX.symm), SetLike.coe_injective (hTY'.trans hY.symm)⟩
  · intro _ k _ _
    exact ⟨(coreJetSubmodule E J S.atlas g μ A.val.val D 1 k).topologicalClosure,
      sourceClosedCarrier k, (actual_target_core S (k + 1)).topologicalClosure.zero_mem⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDSourceAndSelfDualTargetHaveTheirExactClosedCarriers
