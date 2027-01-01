import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03MetricDensity
noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I06956
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
    {A : NativeAtlasData M} {V : A.Chart → Type v}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
/-- The SAME original metric's Gram density, not an arbitrary scalar. -/
abbrev metricDensity (g : NativeMetricData A) := NativeChartWeakJets.nativeMetricDensity g
theorem metricDensity_positive (g : NativeMetricData A) (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) : 0 < metricDensity g i x :=
  NativeChartWeakJets.nativeMetricDensity_pos g i x hx
theorem metricDensity_smooth (g : NativeMetricData A) (i : A.Chart) :
    ContDiffOn ℝ ∞ (metricDensity g i) (A.domain i) :=
  NativeChartWeakJets.nativeMetricDensity_smooth g i
/-- Canonical positive Hodge projector on the original full alternating
coefficient space. No extension field or arbitrary extension choice. -/
def positiveProjection (H : NativeHodgeTwoData A V) (i : A.Chart) (x : A.Model) :
    NativeAlternating A.dimension 2 (V i) →L[ℝ] NativeAlternating A.dimension 2 (V i) :=
  (1/2:ℝ) • (ContinuousLinearMap.id ℝ _ + H.star i x)
omit [T2Space M] in
theorem positiveProjection_smooth (H : NativeHodgeTwoData A V) (i : A.Chart) :
    ContDiffOn ℝ ∞ (positiveProjection H i) (A.domain i) :=
  (contDiffOn_const.add (H.smooth i)).const_smul _
omit [T2Space M] in
theorem positiveProjection_fixed (H : NativeHodgeTwoData A V) (i : A.Chart)
    (x : A.Model) (hx : x ∈ A.domain i) (T : NativeAlternating A.dimension 2 (V i)) :
    H.star i x (positiveProjection H i x T) = positiveProjection H i x T := by
  simp only [positiveProjection, smul_apply,
    add_apply, ContinuousLinearMap.id_apply, map_smul, map_add]
  rw [H.involution i x hx T, add_comm (H.star i x T) T]
omit [T2Space M] in
theorem positiveProjection_readback (H : NativeHodgeTwoData A V) (i : A.Chart)
    (x : A.Model) (T : NativeAlternating A.dimension 2 (V i)) (hT : H.star i x T = T) :
    positiveProjection H i x T = T := by
  simp only [positiveProjection, smul_apply,
    add_apply, ContinuousLinearMap.id_apply, hT]
  module
end KnotHolonomy.ContractRevision20261117.SourceForward0306.I06956
