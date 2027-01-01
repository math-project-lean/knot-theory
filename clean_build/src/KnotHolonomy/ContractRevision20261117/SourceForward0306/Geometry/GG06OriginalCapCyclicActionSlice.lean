import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG07PhysicalFullDeckWindows
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06FiniteDeckSlice
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledChartedSpace
open SourceCapFullDiskTransition SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261114 SourceCapInteriorPositiveDeckHomeomorphism074 SourceCapFilledPositiveDeckHomeomorphism074
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open GG06 GP02 SourceOpenCollarGluing
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "F" => capFilledPositiveDeck x d n
local notation "Y" => CapFilledCarrier x d n
local notation "I4" => 𝓡∂ 4
open GG07 ActualCapFilledPositiveDeckPeriod074
theorem periodicIterate_mod (k : ℕ) : F^[k%n]=F^[k] := by
  calc
    _ = F^[k%n] ∘ (F^[n])^[k/n] := by rw [capFilledPositiveDeck_iterate_period]; simp
    _ = F^[k%n+n*(k/n)] := by rw [Function.iterate_add,Function.iterate_mul]
    _ = _ := by rw [Nat.mod_add_div]
include hn in
def outgoingCyclicAction : MulAction (Multiplicative (ZMod n)) (outgoingFullPiece x d n) where
  smul g r := routedSheet x d n g.toAdd.val r
  one_smul r := by change routedSheet x d n (0:ZMod n).val r = r; rw [ZMod.val_zero]; rfl
  mul_smul g h r := by
    letI : NeZero n := ⟨hn.ne'⟩
    apply Subtype.ext
    change F^[(g.toAdd+h.toAdd).val] r.val = F^[g.toAdd.val] (F^[h.toAdd.val] r.val)
    rw [ZMod.val_add,periodicIterate_mod,samePiece_comp]
include hn in
theorem outgoingCyclic_slice (r : outgoingFullPiece x d n) (U : Set (outgoingFullPiece x d n))
    (hu : IsOpen U) (hr : r ∈ U) :
    ∃ V : Set (outgoingFullPiece x d n), IsOpen V ∧ r ∈ V ∧ V ⊆ U ∧
      (∀ a : ZMod n,routedSheet x d n a.val r=r → ∀ z∈V,routedSheet x d n a.val z ∈ V) ∧
      (∀ a : ZMod n,routedSheet x d n a.val r≠r → ∀ z∈V,routedSheet x d n a.val z ∉ V) := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI := outgoingCyclicAction x d n hn
  have c (g : Multiplicative (ZMod n)) : Continuous (fun z : outgoingFullPiece x d n => g • z) :=
    (((filledSheetHomeo x d n hn ⟨g.toAdd.val,ZMod.val_lt _⟩).continuous).comp continuous_subtype_val).subtype_mk _
  obtain ⟨V,vo,vr,vu,fix,move⟩ := finite_stabilizer_slice c r U hu hr
  exact ⟨V,vo,vr,vu,fun a => fix (Multiplicative.ofAdd a),fun a => move (Multiplicative.ofAdd a)⟩
#print axioms outgoingCyclicAction
#print axioms outgoingCyclic_slice
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
