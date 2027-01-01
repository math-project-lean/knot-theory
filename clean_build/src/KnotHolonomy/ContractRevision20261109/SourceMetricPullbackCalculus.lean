import KnotHolonomy.ContractRevision20261109.SourceOpenMetricRestriction

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Manifold
open scoped Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceMetricPullbackCalculus
open SourceOpenMetricRestriction
variable {E H M E' H' N E'' H'' P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  [TopologicalSpace P] [ChartedSpace H'' P]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  (K : ModelWithCorners ℝ E'' H'')

theorem metric_pullback_comp (f : M → N) (g : N → P)
    (metric : ∀ q : P, TangentSpace K q →L[ℝ] TangentSpace K q →L[ℝ] ℝ)
    (y : M) (hf : MDifferentiableAt I J f y) (hg : MDifferentiableAt J K g (f y))
    (u v : TangentSpace I y) :
    metric (g (f y)) (mfderiv I K (g ∘ f) y u) (mfderiv I K (g ∘ f) y v) =
      metric (g (f y))
        (mfderiv J K g (f y) (mfderiv I J f y u))
        (mfderiv J K g (f y) (mfderiv I J f y v)) := by
  rw [mfderiv_comp y hg hf]
  rfl

theorem metric_pullback_congr (f g : M → N) (he : f = g)
    (metric : ∀ q : N, TangentSpace J q →L[ℝ] TangentSpace J q →L[ℝ] ℝ)
    (y : M) (u v : TangentSpace I y) :
    metric (f y) (mfderiv I J f y u) (mfderiv I J f y v) =
      metric (g y) (mfderiv I J g y u) (mfderiv I J g y v) := by
  subst g
  rfl

theorem open_metric_square (U O : TopologicalSpace.Opens M)
    (f : M → N) (g : O → N) (he : ∀ y, g y = f y.val)
    (T : U → O) (hTval : ∀ y, (T y).val = y.val)
    (metric : ∀ q : N, TangentSpace J q →L[ℝ] TangentSpace J q →L[ℝ] ℝ)
    (y : U) (hf : MDifferentiableAt I J f y.val)
    (hg : MDifferentiableAt I J g (T y)) (hT : MDifferentiableAt I I T y)
    (u v : TangentSpace I y) :
    metric (f y.val)
      (mfderiv I J f y.val (mfderiv I I (Subtype.val : U → M) y u))
      (mfderiv I J f y.val (mfderiv I I (Subtype.val : U → M) y v)) =
      metric (g (T y))
        (mfderiv I J g (T y) (mfderiv I I T y u))
        (mfderiv I J g (T y) (mfderiv I I T y v)) := by
  have hcomp : ∀ z, (g ∘ T) z = f z.val :=
    fun z => (he (T z)).trans (congrArg f (hTval z))
  exact (open_restrict_metric I J U f (g ∘ T) hcomp metric y hf u v).trans
    (metric_pullback_comp I I J T g metric y hT hg u v)

#print axioms metric_pullback_comp
#print axioms open_metric_square
end KnotHolonomy.ContractRevision20261109.SourceMetricPullbackCalculus
