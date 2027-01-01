import KnotHolonomy.ContractRevision20261109.SourceOpenRestrictionCalculus

/-! State the required scalar metric comparison directly. Keeping the
generic fiber types inside this lemma avoids expanding two actual chart
values merely to compare their tangent-space instance parameters. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Manifold
open scoped Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceOpenMetricRestriction
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')

theorem open_restrict_metric (U : TopologicalSpace.Opens M)
    (f : M → N) (g : U → N) (he : ∀ y, g y = f y.val)
    (metric : ∀ q : N, TangentSpace J q →L[ℝ] TangentSpace J q →L[ℝ] ℝ)
    (y : U) (hf : MDifferentiableAt I J f y.val) (u v : TangentSpace I y) :
    metric (f y.val)
      (mfderiv I J f y.val (mfderiv I I (Subtype.val : U → M) y u))
      (mfderiv I J f y.val (mfderiv I I (Subtype.val : U → M) y v)) =
      metric (g y) (mfderiv I J g y u) (mfderiv I J g y v) := by
  have hfun : g = f ∘ Subtype.val := funext he
  subst g
  rw [mfderiv_comp y hf
    ((contMDiff_subtype_val (I := I) (n := ∞) y).mdifferentiableAt (by simp))]
  rfl

#print axioms open_restrict_metric
end KnotHolonomy.ContractRevision20261109.SourceOpenMetricRestriction
