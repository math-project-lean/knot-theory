import Original1099SameC0SelectedMu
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

theorem outgoing1100_fiber_iterates_injective (hn : 0<n)
 (y : SourceCapComplement x d) (b : capCyclicCoverProjection x d n ⁻¹' {y}) :
 Function.Injective (fun j : Fin n => (capPositiveDeckFiber x d n y)^[j.val] b) := by
 let : NeZero n := ⟨hn.ne'⟩
 intro i j h
 have c := congrArg (capCyclicFiberCoordinate x d n y) h
 rw [capPositiveDeckFiber_iterate_coordinate,capPositiveDeckFiber_iterate_coordinate] at c
 have cast : (i.val : ZMod n)=(j.val : ZMod n) := add_left_cancel c
 have vals := congrArg ZMod.val cast
 apply Fin.ext
 simpa only [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] using vals

theorem outgoing1100_actual_sheet (e : CapCyclicComplementCover x d n) :
 IsOpen (Outgoing809.actual966Sheet x d n e) ∧
 capCoverInclusion x d n e ∈ Outgoing809.actual966Sheet x d n e ∧
 Set.InjOn (capBranchedProjection x d n) (Outgoing809.actual966Sheet x d n e) :=
 Outgoing809.actual966_sheet_data x d n e
#print axioms outgoing1100_fiber_iterates_injective
#print axioms outgoing1100_actual_sheet
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
