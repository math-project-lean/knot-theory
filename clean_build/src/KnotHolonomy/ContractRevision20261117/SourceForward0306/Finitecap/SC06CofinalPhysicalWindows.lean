import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06ActualUniformBoundaryGerm
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07InteriorFactorizationV2
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
open GC01 SC01 SC07 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceActualCapInteriorModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "F" => CapFilledCarrier x d n
local notation "Bc" => actualBoundary x d n hn
variable (A : ActualNativeCollarData x d n hn)
theorem everyBoundaryNeighborhood_contains_specificWindow (U : Set F) (hO : IsOpen U) (hB : Bc ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ δ < A.time ∧ ∀ b : Bc, ∀ t ∈ Ico 0 δ, A.flow (b.val,t) ∈ U := by
  letI := capFilledChartedSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI : CompactSpace Bc := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  let j : Bc × ↥(Ico 0 A.time) → ↥(Bc ×ˢ Ico 0 A.time) :=
    fun z => ⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst |>.prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  let g : C(Bc × ↥(Ico 0 A.time), F) := ⟨fun z => (A.homeomorph (j z)).val,
    continuous_subtype_val.comp (A.homeomorph.continuous.comp hj)⟩
  have he (b : Bc) (t : ↥(Ico 0 A.time)) : g (b,t) = A.flow (b.val,t.val) := A.readback _
  obtain ⟨δ,hδ,hδ',hh⟩ := uniform_collar_window A.time_pos g U hO (fun b => by
    rw [he,A.initial b.val b.property]; exact hB b.property)
  refine ⟨δ,hδ,hδ',?_⟩
  intro b t ht
  let q : ↥(Ico 0 A.time) := ⟨t,ht.1,ht.2.trans hδ'⟩
  exact (he b q) ▸ hh b q ht.2
def physicalWindowSet (r : ℝ) : Set F :=
  Subtype.val '' (A.homeomorph '' {q : CollarDomain Bc A.time | q.val.2 < r})
theorem physicalWindowSet_open (r : ℝ) : IsOpen (physicalWindowSet x d n hn A r) := by
  apply A.image_open.isOpenMap_subtype_val
  apply A.homeomorph.isOpenMap
  exact isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const
theorem physicalWindowSet_containsBoundary {r : ℝ} (hr : 0 < r) : Bc ⊆ physicalWindowSet x d n hn A r := by
  intro p hp
  let q : CollarDomain Bc A.time := ⟨(p,0),hp,le_rfl,A.time_pos⟩
  exact ⟨A.homeomorph q,⟨q,hr,rfl⟩,(A.readback q).trans (A.initial p hp)⟩
theorem physicalWindowSet_interior_positive {r : ℝ} {p : F} (hp : p ∈ capInteriorOpen x d n hn)
    (hU : p ∈ physicalWindowSet x d n hn A r) :
    ∃ b : Bc, ∃ t ∈ Ioo 0 r, A.flow (b.val,t) = p := by
  obtain ⟨y,⟨q,hq,rfl⟩,rfl⟩ := hU
  have hzero (b : Bc) : (A.homeomorph ⟨(b.val,0),b.property,le_rfl,A.time_pos⟩).val = b.val :=
    (A.readback _).trans (A.initial b.val b.property)
  have hh : (A.homeomorph q).val ∉ Bc := by simpa [actualBoundary] using hp
  exact ⟨⟨q.val.1,q.property.1⟩,q.val.2,⟨(collarPos_iff Bc A.time A.homeomorph A.time_pos hzero q).mp hh,hq⟩,(A.readback q).symm⟩
#print axioms everyBoundaryNeighborhood_contains_specificWindow
#print axioms physicalWindowSet_open
#print axioms physicalWindowSet_interior_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
