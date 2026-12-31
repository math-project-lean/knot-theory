import KnotHolonomy.ProofExecution20261113.OriginalTheStandardComplexLineHasItsGenuineSmoothDualAndSplit

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 132000
set_option maxHeartbeats 1100000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Bundle Manifold
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalTheStandardComplexLineHasItsGenuineSmoothDualAndSplit

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualFramedLineUsesItsWholeUnitChartAtBothEnds

private theorem standard_unit (M : Type) [TopologicalSpace M] (q : M) :
    ‖(Bundle.Trivial.trivialization M ℂ).symmL ℂ q 1‖ = 1 := by
  rw [Bundle.Trivial.symmL_trivialization]
  exact norm_one

theorem one_actual_framed_line_uses_its_whole_unit_chart_at_both_ends :
    ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
      letI := G.ambientCharts
      letI := G.ambientManifold
      ∃ L : ASDSectors.FramedLine.{0} d G,
        L.outer.baseSet = Set.univ ∧ L.inner = L.outer ∧
        ∀ q : Completion.Ambient d, ‖L.outer.symmL ℂ q 1‖ = 1 := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨h, ⟨reg⟩⟩ :=
    the_standard_complex_line_has_its_genuine_smooth_dual_and_split (Completion.Ambient d)
  let L : NativeHermitianLine.{0} (Completion.Ambient d) :=
    { Fiber := Bundle.Trivial (Completion.Ambient d) ℂ, normSquare_smooth := h }
  let t := Bundle.Trivial.trivialization (Completion.Ambient d) ℂ
  let F : FramedLineData.{0} (Completion.Ambient d)
      (Completion.outerEnd d) (Completion.innerEndMap d) :=
    { line := L
      splitRegularity := reg
      outer := t
      inner := t
      outerLinear := Bundle.Trivial.trivialization.isLinear ℂ (Completion.Ambient d) ℂ
      innerLinear := Bundle.Trivial.trivialization.isLinear ℂ (Completion.Ambient d) ℂ
      outerAtlas := ⟨rfl⟩
      innerAtlas := ⟨rfl⟩
      outer_end := Set.subset_univ _
      inner_end := Set.subset_univ _
      outer_unit := fun p => standard_unit _ (Completion.outerEnd d p)
      inner_unit := fun p => standard_unit _ (Completion.innerEndMap d p) }
  exact ⟨F, rfl, rfl, standard_unit (Completion.Ambient d)⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
      letI := G.ambientCharts
      letI := G.ambientManifold
      ∃ L : ASDSectors.FramedLine.{0} d G,
        L.outer.baseSet = Set.univ ∧ L.inner = L.outer ∧
        ∀ q : Completion.Ambient d, ‖L.outer.symmL ℂ q 1‖ = 1 := one_actual_framed_line_uses_its_whole_unit_chart_at_both_ends

end KnotHolonomy.ProofExecution20261113.OriginalOneActualFramedLineUsesItsWholeUnitChartAtBothEnds
