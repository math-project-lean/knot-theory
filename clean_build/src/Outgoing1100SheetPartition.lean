import Outgoing1100ActualSheetsV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceActualCapCyclicFibers SourceActualCapPositiveDeck SourceActualCapSlitDeck
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)



/-- The original covering sheet gives a nonempty, pairwise disjoint family indexed by exactly Fin n. -/
theorem outgoing1100_original_sheet_partition (hn : 0<n)
 (e : CapCyclicComplementCover x d n) :
 let U := Outgoing809.actual966Sheet x d n e
 capBranchedProjection x d n ⁻¹' (capBranchedProjection x d n '' U) =
    ⋃ j : Fin n, (capFilledPositiveDeck x d n)^[j.val] '' U ∧
 Pairwise (fun i j : Fin n => Disjoint
   ((capFilledPositiveDeck x d n)^[i.val] '' U)
   ((capFilledPositiveDeck x d n)^[j.val] '' U)) ∧
 (∀ j : Fin n, ((capFilledPositiveDeck x d n)^[j.val] '' U).Nonempty) := by
 intro U
 refine ⟨outgoing1100_exact_saturation x d n hn U,
   outgoing1100_sheet_translates_disjoint x d n hn e U (fun _ h=>h),?_⟩
 intro j
 exact ⟨_,⟨capCoverInclusion x d n e,(Outgoing809.actual966_sheet_data x d n e).2.1,rfl⟩⟩
#print axioms outgoing1100_original_sheet_partition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
