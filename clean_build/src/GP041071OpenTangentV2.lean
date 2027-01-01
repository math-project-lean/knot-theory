import GP041070ActualNormalFiber
noncomputable section
set_option autoImplicit false
open Set Function Manifold Topology Filter
open scoped Manifold ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041071
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "I4" => 𝓘(ℝ,V)

/-- The canonical tangent identification for an actual open submanifold. -/
theorem openInclusion_mfderiv_eq_id {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    (U : TopologicalSpace.Opens M) (p : U) :
    mfderiv I4 I4 (Subtype.val : U → M) p = ContinuousLinearMap.id ℝ V := by
  have hD : MDifferentiableAt I4 I4 (Subtype.val : U → M) p :=
    (contMDiff_subtype_val (n := ∞) p).mdifferentiableAt (by simp)
  have he : writtenInExtChartAt I4 I4 p (Subtype.val : U → M) =ᶠ[𝓝 (extChartAt I4 p p)] id := by
    let A := chartAt V p.val
    let R := chartAt V p
    have hin : R.target ∈ 𝓝 (R p) :=
      R.open_target.mem_nhds (R.map_source (mem_chart_source V p))
    change (fun z => A (R.symm z).val) =ᶠ[𝓝 (R p)] id
    filter_upwards [hin] with z hzt
    change R (R.symm z) = z
    exact R.right_inv hzt
  unfold mfderiv
  rw [ite_eq_left hD]
  change (fderivWithin ℝ (writtenInExtChartAt I4 I4 p (Subtype.val : U → M))
    (range (I4 : V → V)) (extChartAt I4 p p)) = _
  rw [show range (I4 : V → V) = univ by simp, fderivWithin_univ, he.fderiv_eq, fderiv_id]

#print axioms openInclusion_mfderiv_eq_id
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041071
