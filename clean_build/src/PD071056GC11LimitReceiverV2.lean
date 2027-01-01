import PD071056CompactLimit
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Manifold CategoryTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open GC02 GC03 GC07
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]

theorem original_compact_representative_refinement {m : ℕ} (L : E ≃L[ℝ] Coord m)
    (G : FibreTensor (M:=Y) 𝓘(ℝ,E)) (F N collar : Set Y) (height : Y → ℝ)
    (R : Y → E →L[ℝ] E) (sgn : Y → Y → ℝ)
    (H : GC11Data L G F N collar height R sgn)
    (M : ModuleCat.{0} ℚ) (q : ℕ) (K : CompactSupportIndex (TopCat.of Y))
    (O : Set Y) (kF : K.val ⊆ F) (hO : IsOpen O) (kO : K.val ⊆ O)
    (x : SupportStage (TopCat.of Y) M q K) :
    ∃ C : CompactSupportIndex (TopCat.of Y), K.val ⊆ interior C.val ∧ C.val ⊆ O ∧
      ∃ hKC : K ≤ C,
        compactSupportOf (TopCat.of Y) M q C (supportStageMap (TopCat.of Y) M q K C hKC x) =
          compactSupportOf (TopCat.of Y) M q K x := by
  let : DecidableEq (CompactSupportIndex (TopCat.of Y)) := supportIndexDecidableEq (TopCat.of Y)
  obtain ⟨C,hC,inside,sub⟩ := original_compact_hull L G F N collar height R sgn H
    K.val O K.property kF hO kO
  refine ⟨⟨C,hC⟩,inside,sub,inside.trans interior_subset,?_⟩
  exact Module.DirectLimit.of_f
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
