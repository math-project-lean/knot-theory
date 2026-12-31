import KnotHolonomy.ProofExecution20261113.OriginalTheWholeUnitChartExtendsOverTheActualZeroIntegerSites
import KnotHolonomy.ProofExecution20261113.OriginalOneActualFramedLineUsesItsWholeUnitChartAtBothEnds

noncomputable section

open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 ASDSectors

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 65536
set_option maxHeartbeats 300000000
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false
open KnotHolonomy.ProofExecution20261113.OriginalTheWholeUnitChartExtendsOverTheActualZeroIntegerSites
open KnotHolonomy.ProofExecution20261113.OriginalOneActualFramedLineUsesItsWholeUnitChartAtBothEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualZeroSectorHasTheSameGlobalUnitFrameAtBothEnds

/-- The compact zero sector inherits the same globally normalized chart at both ends. -/
theorem one_actual_zero_sector_has_the_same_global_unit_frame_at_both_ends :
    ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ A : ASDSectors.LineSector.{0} d G (fun _ => -(0 : ℤ)),
    let L := A.toFramedLine
    L.outer.baseSet = Set.univ ∧ L.inner = L.outer ∧
      ∀ q : Completion.Ambient d, ‖L.outer.symmL ℂ q 1‖ = 1 := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨L, ho, hi, hu⟩ :=
    one_actual_framed_line_uses_its_whole_unit_chart_at_both_ends G
  obtain ⟨A, hA⟩ :=
    the_whole_unit_chart_extends_over_the_actual_zero_integer_sites G L ho hi
  refine ⟨A, ?_⟩
  rw [hA]
  exact ⟨ho, hi, hu⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ A : ASDSectors.LineSector.{0} d G (fun _ => -(0 : ℤ)),
    let L := A.toFramedLine
    L.outer.baseSet = Set.univ ∧ L.inner = L.outer ∧
      ∀ q : Completion.Ambient d, ‖L.outer.symmL ℂ q 1‖ = 1 := one_actual_zero_sector_has_the_same_global_unit_frame_at_both_ends

end KnotHolonomy.ProofExecution20261113.OriginalOneActualZeroSectorHasTheSameGlobalUnitFrameAtBothEnds
