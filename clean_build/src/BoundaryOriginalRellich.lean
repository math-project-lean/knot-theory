import BoundarySobolevLocalized
import BoundaryPhysicalSchwartz
import BoundaryOriginalOrderDrop
import RellichOriginalStageTransport
import RellichOriginalApproximation

/-! Actual E10/E16 -> E29 on the unchanged original three-dimensional
boundary Hm and compact stage, with all original four probes. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeWeakJetFaithfulness NativeCompactMultipliers
open BoundaryActualSobolev P033OriginalBoundaryNegativeDual
open P038.Cutoffs P038.LocalizedCompletion P038.BoundarySobolev
open P038.BoundaryStageProjections P038.BoundaryCoordinates
open P038.RellichOriginalStageTransport P038.RellichLocalJetNorm
namespace P038.BoundaryRellich
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local instance boundaryRellichCoreAddCommGroup : AddCommGroup (BoundaryActualCore.Core S hS side) :=
  P038.StageInstances.linearCoreAddGroup (BoundaryActualTransport.transport S hS side)
local instance boundaryRellichCoreModule : Module ℝ (BoundaryActualCore.Core S hS side) :=
  (BoundaryActualCore.Core S hS side).module
local instance boundaryRellichCompactAddCommGroup (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3) :
    AddCommGroup (boundaryCompactStage S hS side i Q) := Submodule.addCommGroup _
local instance boundaryRellichCompactModule (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3) :
    Module ℝ (boundaryCompactStage S hS side i Q) := (boundaryCompactStage S hS side i Q).module

def chartLocalization (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3) (hQ : IsCompact Q)
    (hQU : Q ⊆ (A).domain i) (c : NativeCutoff A i Q) (circle0 : Circle) (m : ℕ) : PhysicalStage S hS side i Q circle0 m →L[ℝ] SchwartzGraphCompletion 3 12 m :=
  (ChartStage S hS side i Q hQ hQU c m).subtypeL.comp
    (equivalence S hS side i Q hQ hQU c circle0 m).toContinuousLinearMap

theorem chartLocalization_core (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3) (hQ : IsCompact Q)
    (hQU : Q ⊆ (A).domain i) (c : NativeCutoff A i Q) (circle0 : Circle) (m : ℕ) (s : boundaryCompactStage S hS side i Q) :
    chartLocalization S hS side i Q hQ hQU c circle0 m
      (stageInsertion (insertion S hS side i Q circle0 m) s) =
        chartCore S hS side i Q hQ hQU c m s :=
  congrArg Subtype.val (equivalence_core S hS side i Q hQ hQU c circle0 m s)

theorem chartLocalization_lower (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3) (hQ : IsCompact Q)
    (hQU : Q ⊆ (A).domain i) (c : NativeCutoff A i Q) (circle0 : Circle) (m : ℕ) (u : PhysicalStage S hS side i Q circle0 m) :
    ‖u‖ ≤ ‖(equivalence S hS side i Q hQ hQU c circle0 m).symm.toContinuousLinearMap‖ *
      ‖chartLocalization S hS side i Q hQ hQU c circle0 m u‖ := by
  let e := equivalence S hS side i Q hQ hQU c circle0 m
  change ‖u‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e u‖
  have h := e.symm.toContinuousLinearMap.le_opNorm (e u)
  simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using h

theorem actual_orderDrop_isCompact (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3) (hQ : IsCompact Q)
    (hQU : Q ⊆ (A).domain i) (c : NativeCutoff A i Q) (circle0 : Circle) (m : ℕ) :
    IsCompactOperator (P038.BoundaryOrderDrop.compactOrderDrop S hS side circle0 i Q m) := by
  let I (k : ℕ) := insertion S hS side i Q circle0 k
  let R (k : ℕ) := chartLocalization S hS side i Q hQ hQU c circle0 k
  let e := equivalence S hS side i Q hQ hQU c circle0 m
  apply compact_original_orderDrop 3 12 m Q hQ
    (stageInsertion (I (m+1))) (stageInsertion_dense (I (m+1)))
    (stageInsertion (I m)) (stageInsertion_dense (I m))
    (R (m+1)) (R m) ⟨‖e.symm.toContinuousLinearMap‖,ContinuousLinearMap.opNorm_nonneg e.symm.toContinuousLinearMap⟩
    (chartLocalization_lower S hS side i Q hQ hQU c circle0 m)
    (fun s => (show SchwartzGraphCore 3 12 m from chartSchwartz S hS side i Q hQ hQU c s))
  · intro s
    exact (chartLocalization_core S hS side i Q hQ hQU c circle0 m s).trans
      (chartCore_sameSchwartz S hS side i Q hQ hQU c m s)
  · intro s
    exact chartSchwartz_support S hS side i Q hQ hQU c s
  · intro s
    change localFiniteJet 3 12 m Q hQ
      (R m (P038.BoundaryOrderDrop.compactOrderDrop S hS side circle0 i Q m
        (stageInsertion (P038.BoundaryOrderDrop.compactInsertion S hS side circle0 i Q (m+1)) s))) = _
    rw [P038.BoundaryOrderDrop.compactOrderDrop_core]
    change localFiniteJet 3 12 m Q hQ
      (chartLocalization S hS side i Q hQ hQU c circle0 m (stageInsertion (I m) s)) =
      P038.RellichOriginalWeightedSlot.restrictedFiniteJet 3 12 m Q hQ
        (chartLocalization S hS side i Q hQ hQU c circle0 (m+1) (stageInsertion (I (m+1)) s))
    rw [chartLocalization_core,chartLocalization_core,chartCore_sameSchwartz,chartCore_sameSchwartz]
    exact sameSchwartz_core_order 3 12 m Q hQ _

theorem original_orderDrop_zeroth (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3) (hQ : IsCompact Q)
    (hQU : Q ⊆ (A).domain i) (c : NativeCutoff A i Q) (circle0 : Circle) (m : ℕ) (u : PhysicalStage S hS side i Q circle0 (m+1)) :
    completedWeakSlot 3 12 (m+1) (zeroJetIndex 3 (m+1))
      (chartLocalization S hS side i Q hQ hQU c circle0 (m+1) u) =
    completedWeakSlot 3 12 m (zeroJetIndex 3 m)
      (chartLocalization S hS side i Q hQ hQU c circle0 m
        (P038.BoundaryOrderDrop.compactOrderDrop S hS side circle0 i Q m u)) := by
  let R (k : ℕ) := chartLocalization S hS side i Q hQ hQU c circle0 k
  let D := P038.BoundaryOrderDrop.compactOrderDrop S hS side circle0 i Q m
  refine DenseRange.induction_on (stageInsertion_dense (insertion S hS side i Q circle0 (m+1)))
    (p := fun v => completedWeakSlot 3 12 (m+1) (zeroJetIndex 3 (m+1)) (R (m+1) v) =
      completedWeakSlot 3 12 m (zeroJetIndex 3 m) (R m (D v))) u ?_ ?_
  · exact isClosed_eq ((completedWeakSlot 3 12 (m+1) (zeroJetIndex 3 (m+1))).continuous.comp (R (m+1)).continuous)
      ((completedWeakSlot 3 12 m (zeroJetIndex 3 m)).continuous.comp ((R m).continuous.comp D.continuous))
  · intro s
    change _ = completedWeakSlot 3 12 m (zeroJetIndex 3 m) (R m
      (P038.BoundaryOrderDrop.compactOrderDrop S hS side circle0 i Q m
        (stageInsertion (P038.BoundaryOrderDrop.compactInsertion S hS side circle0 i Q (m+1)) s)))
    rw [P038.BoundaryOrderDrop.compactOrderDrop_core]
    change completedWeakSlot 3 12 (m+1) (zeroJetIndex 3 (m+1))
        (chartLocalization S hS side i Q hQ hQU c circle0 (m+1) (stageInsertion (insertion S hS side i Q circle0 (m+1)) s)) =
      completedWeakSlot 3 12 m (zeroJetIndex 3 m)
        (chartLocalization S hS side i Q hQ hQU c circle0 m (stageInsertion (insertion S hS side i Q circle0 m) s))
    rw [chartLocalization_core,chartLocalization_core,chartCore_sameSchwartz,chartCore_sameSchwartz]
    exact (completedWeakJet_zero_core 3 12 (m+1)
      (show SchwartzGraphCore 3 12 (m+1) from chartSchwartz S hS side i Q hQ hQU c s)).trans
        (completedWeakJet_zero_core 3 12 m
          (show SchwartzGraphCore 3 12 m from chartSchwartz S hS side i Q hQ hQU c s)).symm

theorem actual_orderDrop_injective (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3) (hQ : IsCompact Q)
    (hQU : Q ⊆ (A).domain i) (c : NativeCutoff A i Q) (circle0 : Circle) (m : ℕ) :
    Function.Injective (P038.BoundaryOrderDrop.compactOrderDrop S hS side circle0 i Q m) := by
  intro u v huv
  apply (equivalence S hS side i Q hQ hQU c circle0 (m+1)).injective
  apply Subtype.ext
  apply completedWeakH0_injective 3 12 (m+1)
  change completedWeakSlot 3 12 (m+1) (zeroJetIndex 3 (m+1))
      (chartLocalization S hS side i Q hQ hQU c circle0 (m+1) u) =
    completedWeakSlot 3 12 (m+1) (zeroJetIndex 3 (m+1))
      (chartLocalization S hS side i Q hQ hQU c circle0 (m+1) v)
  rw [original_orderDrop_zeroth,original_orderDrop_zeroth,huv]

/-- The E29 consumer receives the cutoffs actually produced by E16, the
original S/side/circle0 physical Hm, and the same original compact core. -/
theorem actualBoundary_E10_E16_E29 (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3) (hQ : IsCompact Q)
    (hQU : Q ⊆ (A).domain i) (circle0 : Circle) (m : ℕ) :
    Function.Injective (P038.BoundaryOrderDrop.compactOrderDrop S hS side circle0 i Q m) ∧
    IsCompact (closure ((P038.BoundaryOrderDrop.compactOrderDrop S hS side circle0 i Q m) '' Metric.closedBall 0 1)) ∧
    (∀ s : boundaryCompactStage S hS side i Q,
      P038.BoundaryOrderDrop.compactOrderDrop S hS side circle0 i Q m
        (stageInsertion (P038.BoundaryOrderDrop.compactInsertion S hS side circle0 i Q (m+1)) s) =
      stageInsertion (P038.BoundaryOrderDrop.compactInsertion S hS side circle0 i Q m) s) ∧
    (∀ s : boundaryCompactStage S hS side i Q, ∀ j : Fin 4, ∀ x : (A).Model,
      (boundaryCompactProbe S hS side i Q hQ hQU j s).val x = slots (s.val.val i x) j) := by
  let c0 := (boundaryNestedCutoffs S hS side i Q hQ hQU).inner
  exact ⟨actual_orderDrop_injective S hS side i Q hQ hQU c0 circle0 m,
    (actual_orderDrop_isCompact S hS side i Q hQ hQU c0 circle0 m).isCompact_closure_image_closedBall
      (f := (P038.BoundaryOrderDrop.compactOrderDrop S hS side circle0 i Q m).toLinearMap) 1,
    P038.BoundaryOrderDrop.compactOrderDrop_core S hS side circle0 i Q m,
    four_probe_readback S hS side i Q hQ hQU⟩

#print axioms actualBoundary_E10_E16_E29
end P038.BoundaryRellich
