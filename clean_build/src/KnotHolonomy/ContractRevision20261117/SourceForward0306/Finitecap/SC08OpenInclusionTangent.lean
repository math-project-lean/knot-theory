import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07PullbackComposition
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

theorem sc08OpenInclusionDeriv (U : TopologicalSpace.Opens M) (p : U) :
    mfderiv I I (Subtype.val : U → M) p = ContinuousLinearMap.id ℝ E := by
  have hD : MDifferentiableAt I I (Subtype.val : U → M) p :=
    (contMDiff_subtype_val (n := ∞) p).mdifferentiableAt (by simp)
  have he : writtenInExtChartAt I I p (Subtype.val : U → M) =ᶠ[𝓝[range I] (extChartAt I p p)] id := by
    let R := extChartAt I p
    have hp : p ∈ R.source := mem_extChartAt_source p
    filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem (R.map_source hp)] with z hz
    change (extChartAt I p.val) (R.symm z).val = z
    exact R.right_inv hz
  unfold mfderiv
  rw [if_pos hD]
  change fderivWithin ℝ (writtenInExtChartAt I I p (Subtype.val : U → M))
    (range (I : H → E)) (extChartAt I p p) = _
  have he0 : writtenInExtChartAt I I p (Subtype.val : U → M) (extChartAt I p p) = extChartAt I p p := by
    change (extChartAt I p.val) (((extChartAt I p).symm ((extChartAt I p) p)).val) = _
    rw [(extChartAt I p).left_inv (mem_extChartAt_source p)]
    rfl
  rw [he.fderivWithin_eq he0]
  exact fderivWithin_id (I.uniqueDiffOn _ (mem_range_self _))
#print axioms sc08OpenInclusionDeriv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
