import BoundaryDensityDeck
import Lean.Util.CollectAxioms

/-! The exact disjoint n-sheet decomposition over an original off-axis
inverse branch, inside the original invariant native domain. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
open Set Function MeasureTheory
open scoped Topology

namespace P038.BoundaryDensity
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Atlas

theorem originalBoundarySheets_partition
    (K : Representative) (n : ℕ) (hn : n ≠ 0) (s : Circle)
    (U : Set E3) (hU : U ⊆ fullChartDomain K s)
    (hdeck : ∀ g : ZMod n, ∀ x ∈ U, fullDeck n hn g x ∈ U)
    (l : OpenPartialHomeomorph E3 S3)
    (he : EqOn l (fullProjection K n s) l.source)
    (hsource : l.source ⊆ U)
    (hAway : ∀ x ∈ l.source, (splitModel x).2 ≠ 0) :
    (Pairwise (Disjoint on fun g : ZMod n => fullDeck n hn g '' l.source)) ∧
      (∀ g : ZMod n, IsOpen (fullDeck n hn g '' l.source)) ∧
      (⋃ g : ZMod n, fullDeck n hn g '' l.source) =
        U ∩ fullProjection K n s ⁻¹' l.target := by
  constructor
  · intro g h hne
    change Disjoint (fullDeck n hn g '' l.source) (fullDeck n hn h '' l.source)
    rw [Set.disjoint_left]
    intro z
    rintro ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
    have hp : fullProjection K n s x = fullProjection K n s y := by
      calc
        _ = fullProjection K n s (fullDeck n hn g x) :=
          (fullProjection_deck K n hn s g x).symm
        _ = fullProjection K n s (fullDeck n hn h y) := congrArg _ (hxz.trans hyz.symm)
        _ = _ := fullProjection_deck K n hn s h y
    have hxy : x = y := l.injOn hx hy ((he hx).trans (hp.trans (he hy).symm))
    subst y
    exact hne (fullDeck_free n hn x (hAway x hx) (hxz.trans hyz.symm))
  constructor
  · intro g
    exact (fullDeck n hn g).toHomeomorph.isOpenMap _ l.open_source
  · ext y
    constructor
    · intro hy
      obtain ⟨g, x, hx, rfl⟩ := mem_iUnion.mp hy
      refine ⟨hdeck g x (hsource hx), ?_⟩
      change fullProjection K n s (fullDeck n hn g x) ∈ l.target
      rw [fullProjection_deck, ← he hx]
      exact l.map_source hx
    · rintro ⟨hyU, hy⟩
      let x := l.symm (fullProjection K n s y)
      have hx : x ∈ l.source := l.map_target hy
      have hxy : fullProjection K n s x = fullProjection K n s y :=
        (he hx).symm.trans (l.right_inv hy)
      obtain ⟨g, hg⟩ := (fullProjection_fibres K n hn s x y
        (hU (hsource hx)) (hU hyU)).mp hxy
      exact mem_iUnion.mpr ⟨g, x, hx, hg⟩

#print axioms originalBoundarySheets_partition

end P038.BoundaryDensity
