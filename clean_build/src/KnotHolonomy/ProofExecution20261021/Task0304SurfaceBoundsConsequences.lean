import KnotHolonomy.ProofExecution20261020.Task0304ActualOrdinarySignature

/-!
# Conditional genus consequences of the original broad surface bounds

The two signature bounds remain explicit premises. This theorem assembles their
arithmetic and infimum consequences with the original upper input; it does not
prove the geometric bounds or the full Task0304 contract.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304SurfaceBoundsConsequences

open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.ProofExecution20261020.Task0304ActualOrdinarySignature

/-- Both original all-witness genus lower bounds and the original ENat equalities,
conditional on the two still-unproved original surface signature bounds. -/
theorem genus_consequences_of_surface_bounds
    (hupper : Task0304.ClassicalUpperInput.{u})
    (hslice : AllSliceSignatureBoundGoal.{u})
    (hseifert : AllSeifertSignatureBoundGoal.{u}) :
    AllSliceGenusLowerGoal.{u} ∧ AllSeifertGenusLowerGoal.{u} ∧
      TargetGenusEqualitiesGoal.{u} := by
  have hsliceLower : AllSliceGenusLowerGoal.{u} := by
    intro m h2 w g hg
    have hm : 0 < m := by omega
    have hb := hslice m hm h2 w g hg
    rw [actualSurfaceOrdinarySignature_goal m hm h2] at hb
    norm_num at hb
    omega
  have hseifertLower : AllSeifertGenusLowerGoal.{u} := by
    intro m h2 w g hg
    have hm : 0 < m := by omega
    have hb := hseifert m hm h2 w g hg
    rw [actualSurfaceOrdinarySignature_goal m hm h2] at hb
    norm_num at hb
    omega
  refine ⟨hsliceLower, hseifertLower, ?_⟩
  intro m h2
  have hseifertInf : (1 : ℕ∞) ≤ classicalSeifertGenus.{u} (targetKnot m) := by
    unfold classicalSeifertGenus
    refine le_iInf fun g => le_iInf fun hg => ?_
    rcases hg with ⟨w, hw⟩
    exact ENat.natCast_le_natCast.mpr (hseifertLower m h2 w g hw)
  have hsliceInf : (1 : ℕ∞) ≤ classicalSliceGenus.{u} (targetKnot m) := by
    unfold classicalSliceGenus
    refine le_iInf fun g => le_iInf fun hg => ?_
    rcases hg with ⟨w, hw⟩
    exact ENat.natCast_le_natCast.mpr (hsliceLower m h2 w g hw)
  exact ⟨le_antisymm (hupper m h2).1 hseifertInf,
    le_antisymm (hupper m h2).2 hsliceInf⟩

end KnotHolonomy.ProofExecution20261021.Task0304SurfaceBoundsConsequences
