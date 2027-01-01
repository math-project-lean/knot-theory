import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Atlas

/-! Finite intersection of the literal native deck translates. This shrinks
an actual local full-chart neighbourhood without removing its branch axis.
The projection, deck derivatives and exact projection fibres remain the
original three-dimensional ones. No additional geometric input is introduced. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryInvariantFullDomain
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open BoundaryI01Atlas

def invariantNeighbourhood (n : ℕ) (hn : n ≠ 0) (U : Set E3) : Set E3 :=
  {x | ∀ g : ZMod n, fullDeck n hn g x ∈ U}

theorem invariantNeighbourhood_isOpen (n : ℕ) (hn : n ≠ 0)
    {U : Set E3} (hU : IsOpen U) : IsOpen (invariantNeighbourhood n hn U) := by
  let _ : NeZero n := ⟨hn⟩
  have h := isOpen_iInter_of_finite
    (fun g : ZMod n => hU.preimage (fullDeck n hn g).continuous)
  convert h using 1
  ext x
  simp only [invariantNeighbourhood, mem_setOf_eq, mem_iInter, mem_preimage]

theorem invariantNeighbourhood_subset (n : ℕ) (hn : n ≠ 0) (U : Set E3) :
    invariantNeighbourhood n hn U ⊆ U := by
  intro x hx
  simpa only [fullDeck_zero] using hx 0

theorem invariantNeighbourhood_mem (n : ℕ) (hn : n ≠ 0) (U : Set E3)
    (g : ZMod n) {x : E3} (hx : x ∈ invariantNeighbourhood n hn U) :
    fullDeck n hn g x ∈ invariantNeighbourhood n hn U := by
  intro h
  simpa only [fullDeck_add] using hx (h+g)

theorem fullDeck_axis (n : ℕ) (hn : n ≠ 0) (g : ZMod n) (x : E3)
    (hx : (splitModel x).2 = 0) : fullDeck n hn g x = x := by
  apply splitModel.injective
  rw [split_fullDeck, hx, map_zero]
  exact (Prod.ext rfl hx.symm)

theorem axis_mem_invariantNeighbourhood (n : ℕ) (hn : n ≠ 0) (U : Set E3)
    {x : E3} (hx : (splitModel x).2 = 0) (hU : x ∈ U) :
    x ∈ invariantNeighbourhood n hn U := by
  intro g
  rw [fullDeck_axis n hn g x hx]
  exact hU

def restrictedDomain (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (U : Set E3) : Set E3 :=
  fullChartDomain K s ∩ invariantNeighbourhood n hn U

theorem restrictedDomain_isOpen (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) {U : Set E3} (hU : IsOpen U) :
    IsOpen (restrictedDomain K n hn s U) :=
  (fullChartDomain_open K s).inter (invariantNeighbourhood_isOpen n hn hU)

theorem restrictedDomain_subset (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (U : Set E3) : restrictedDomain K n hn s U ⊆ U :=
  fun _ hx => invariantNeighbourhood_subset n hn U hx.2

theorem restrictedDomain_mem (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (U : Set E3) (g : ZMod n) {x : E3}
    (hx : x ∈ restrictedDomain K n hn s U) :
    fullDeck n hn g x ∈ restrictedDomain K n hn s U :=
  ⟨fullDeck_mem K n hn s g hx.1, invariantNeighbourhood_mem n hn U g hx.2⟩

theorem axis_mem_restrictedDomain (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (U : Set E3) {x : E3} (hx : (splitModel x).2 = 0)
    (hD : x ∈ fullChartDomain K s) (hU : x ∈ U) :
    x ∈ restrictedDomain K n hn s U :=
  ⟨hD, axis_mem_invariantNeighbourhood n hn U hx hU⟩

theorem restrictedProjection_continuous (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (U : Set E3) :
    ContinuousOn (fullProjection K n s) (restrictedDomain K n hn s U) :=
  (fullProjection_continuous K n s).mono inter_subset_left

theorem restrictedProjection_open (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (U W : Set E3) (hW : IsOpen W)
    (hWD : W ⊆ restrictedDomain K n hn s U) :
    IsOpen (fullProjection K n s '' W) :=
  fullProjection_open K n hn s W hW (hWD.trans inter_subset_left)

theorem restrictedProjection_fibres (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (U : Set E3) (x y : E3)
    (hx : x ∈ restrictedDomain K n hn s U) (hy : y ∈ restrictedDomain K n hn s U) :
    (fullProjection K n s x = fullProjection K n s y ↔
      ∃ g : ZMod n, fullDeck n hn g x = y) :=
  fullProjection_fibres K n hn s x y hx.1 hy.1

theorem restrictedDeck_derivative (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) {U : Set E3} (hU : IsOpen U) (g : ZMod n) (x : E3)
    (hx : x ∈ restrictedDomain K n hn s U) :
    (fullDeck n hn g).toContinuousLinearMap =
      fderivWithin ℝ (fullDeck n hn g) (restrictedDomain K n hn s U) x :=
  ((fullDeck n hn g).hasFDerivAt.hasFDerivWithinAt.fderivWithin
    ((restrictedDomain_isOpen K n hn s hU).uniqueDiffWithinAt hx)).symm

#print axioms axis_mem_restrictedDomain
#print axioms restrictedProjection_fibres
#print axioms restrictedDeck_derivative

end KnotHolonomy.ContractRevision20261125.P003.BoundaryInvariantFullDomain
