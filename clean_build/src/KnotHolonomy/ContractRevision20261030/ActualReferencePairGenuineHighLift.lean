import KnotHolonomy.ContractRevision20261030.ActualReferencePairTailEnergyAssembly
import KnotHolonomy.ContractRevision20261030.ActualOrdinaryPacketPhysicalEnergy

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY until this entire dependency chain has matching complete
kernel-on receipts. In particular the actual packet/energy suppliers in
this file are source drafts, not yet promoted to completed theorems.

This caller removes the intermediate ordinary-packet and tail estimates:
the SAME actual ordinary packet theorem supplies every per-j constant,
the existing actual normal packet supplies the other branch, and the
original finite baseline cover and compact body give global physical
finite-jet energy. The genuine smooth representative and literal original
high-core lift are then obtained from their existing suppliers.

There is no local estimate, global high norm, high-integrability premise,
or bounded linear selection in the public conclusion. The constant is
chosen before every low pair and every genuine forcing. S.order remains
the original order; no replacement for the original outer N(x) is made.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairGenuineHighLift
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualGenuineTargetRangeApproximation ActualReferencePairGlobalEnergyAssembly
open ActualReferencePairTailEnergyAssembly ActualOrdinaryPacketPhysicalEnergy

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

variable {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

include hS hphi in
/-- Actual local, body and both-tail suppliers produce the SAME original
high lift with one constant before all genuine forcing and low pairs. -/
theorem actualReferencePair_genuine_high_lifts
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0) :
    ∃ C : ℝ, ∀ (y : actualGraphTarget S), y ∈ actualGenuineHighTargetCore S →
      ∀ (x : actualReferencePairSpace S D0),
        actualReferencePairOutput S D0 x = actualHighToBaseTarget S y →
          ∃ v : actualGraphSource S, actualReferenceHighToPair S D0 v = x ∧
            ‖v‖ ≤ C*(‖x‖+‖y‖) := by
  have htails := actualReferencePair_two_end_energy_of_ordinary_patches
    S hS hphi (S.order-1) le_rfl D0 hD0
  obtain ⟨Ce,hCe,hend⟩ := htails (by
    intro side anchor p j hj
    obtain ⟨C,hC,hbound⟩ := actualOrdinaryPacket_expanded_slab_energy
      S hS hphi side anchor (S.order-1) le_rfl p j hj
    refine ⟨C,hC,?_⟩
    intro n hn x y hy hout T hT _hOrb hphysical
    exact hbound n hn D0 hD0 x y hy hout T hT hphysical)
  exact actualReferencePair_genuine_high_lifts_of_actual_tails
    S hS hphi D0 hD0 Ce hCe hend

#print axioms actualReferencePair_genuine_high_lifts
end KnotHolonomy.ContractRevision20261030.ActualReferencePairGenuineHighLift
end
