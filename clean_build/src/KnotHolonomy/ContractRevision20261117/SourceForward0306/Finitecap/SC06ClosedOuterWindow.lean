import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06PhysicalWindowInverse
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06SignedNormalCutoff
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
open GC01 SC01 SC07 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceActualCapInteriorModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => actualBoundary x d n hn
local notation "Mi" => ↥(capInteriorOpen x d n hn)
variable (A : ActualNativeCollarData x d n hn) {r : ℝ} (hr : r ≤ A.time) (hp : 0 < r)
def outerSlabF (r : ℝ) : Set Fc := A.flow '' (Bc ×ˢ Icc 0 (r/2))
include hr hp in
theorem outerSlabF_compact : IsCompact (outerSlabF x d n hn A r) := by
  letI := capFilledChartedSpace x d n hn
  have h : Bc ×ˢ Icc 0 (r/2) ⊆ Bc ×ˢ Ico 0 A.time := by
    rintro ⟨b,t⟩ ⟨hb,ht⟩; exact ⟨hb,ht.1,lt_of_le_of_lt ht.2 (by linarith)⟩
  exact ((actualBoundary_compact x d n hn).prod isCompact_Icc).image_of_continuousOn (A.forward_smooth.continuousOn.mono h)
include hr hp in
theorem outerSlabF_inside_open :
    outerSlabF x d n hn A r ⊆ physicalWindowSet x d n hn A r := by
  rintro p ⟨⟨b,t⟩,⟨hb,ht⟩,rfl⟩
  let q : CollarDomain Bc A.time := ⟨(b,t),hb,ht.1,lt_of_le_of_lt ht.2 (by linarith)⟩
  exact ⟨A.homeomorph q,⟨q,lt_of_le_of_lt ht.2 (by linarith),rfl⟩,A.readback q⟩
def closedCutoffCore (r : ℝ) : Set Mi := Subtype.val ⁻¹' outerSlabF x d n hn A r
include hr hp in
theorem closedCutoffCore_closed : IsClosed (closedCutoffCore x d n hn A r) := by
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  exact (outerSlabF_compact x d n hn A hr hp).isClosed.preimage continuous_subtype_val
include hr hp in
theorem closedCutoffCore_inside : closedCutoffCore x d n hn A r ⊆ innerWindowOpen x d n hn A r :=
  fun _ h => outerSlabF_inside_open x d n hn A hr hp h
include hr hp in
theorem inner_cutoff_zero_off_core (p : innerWindowOpen x d n hn A r)
    (hc : p.val ∉ closedCutoffCore x d n hn A r) :
    cutoff r (innerWindowInverse x d n hn A p).2.val = 0 := by
  let z := innerWindowInverse x d n hn A p
  apply cutoff_away hp
  by_contra! ht
  apply hc
  change p.val.val ∈ A.flow '' (Bc ×ˢ Icc 0 (r/2))
  refine ⟨(z.1.val,z.2.val),⟨z.1.property,z.2.property.1.le,le_of_lt ht⟩,?_⟩
  exact (collarInverseMap_mem_and_right_inverse Bc A.time A.flow A.homeomorph A.readback p.val.val
    (innerWindow_image x d n hn A p)).2
#print axioms outerSlabF_compact
#print axioms closedCutoffCore_closed
#print axioms closedCutoffCore_inside
#print axioms inner_cutoff_zero_off_core
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
