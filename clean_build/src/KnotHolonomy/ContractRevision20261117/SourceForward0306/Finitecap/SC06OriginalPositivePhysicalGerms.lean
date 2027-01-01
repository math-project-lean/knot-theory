import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06OriginalPhysicalWindow
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06CofinalPhysicalWindows
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06ActualBoundaryNeighborhoods
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
open GC01 SC01 SC05 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceActualCapInteriorModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "F" => CapFilledCarrier x d n
local notation "Bc" => actualBoundary x d n hn
local notation "Mc" => ↥(capInteriorOpen x d n hn)
local notation "O" => OmegaO x d n hn
variable (A : ActualNativeCollarData x d n hn)
def originalPositiveGerm (k : ℕ) (a b : O k) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ hd : δ < A.time, ∀ z : Bc × positiveWindow δ,
    a.val (windowM x d n hn A hd.le z) = b.val (windowM x d n hn A hd.le z)
theorem quotient_eq_iff_original_positive_window (k : ℕ) (a b : O k) :
    piR x d n hn k a = piR x d n hn k b ↔ originalPositiveGerm x d n hn A k a b := by
  rw [quotient_eq_iff_boundary_germ]
  constructor
  · rintro ⟨U,hU,hB,he⟩
    obtain ⟨δ,hδ,hA,hh⟩ := everyBoundaryNeighborhood_contains_specificWindow x d n hn A U hU hB
    refine ⟨δ,hδ,hA,fun z => he _ ?_⟩
    exact hh z.1 z.2.val ⟨z.2.property.1.le,z.2.property.2⟩
  · rintro ⟨δ,hδ,hA,he⟩
    refine ⟨physicalWindowSet x d n hn A δ,physicalWindowSet_open x d n hn A δ,
      physicalWindowSet_containsBoundary x d n hn A hδ,?_⟩
    intro p hp
    obtain ⟨c,t,ht,hp⟩ := physicalWindowSet_interior_positive x d n hn A p.property hp
    let z : Bc × positiveWindow δ := (c,⟨t,ht⟩)
    have hz : windowM x d n hn A hA.le z = p := Subtype.ext hp
    exact (congrArg (fun u : Mc => a.val u = b.val u) hz).mp (he z)
#print axioms quotient_eq_iff_original_positive_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
