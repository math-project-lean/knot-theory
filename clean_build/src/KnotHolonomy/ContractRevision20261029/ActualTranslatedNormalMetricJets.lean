import KnotHolonomy.ContractRevision20261020.NativeTranslatedCoverGradient

/-!
The literal original normal cover followed by the literal outward physical
end translation has the SAME metric and inverse-metric coefficient germs
as the original smooth full-cover metric. Consequently a compact patch
fixes every finite collection of their coordinate derivative bounds before
the side, translation, anchor, or base-point totalization is chosen.

This is a geometric coefficient estimate for the uniform local elliptic
problem. It does not assert a lift of physical translation to the chosen
normal atlas, an invariant curvature, a uniform curvature Bessel norm, or
an infinite-end weighted trace estimate. The full-cover metric used to
bound the coefficients includes the original normal connection term and
is smooth and positive at the axis; the physical parametrization itself
is evaluated only on its genuine off-axis source and the original t > 1
product end. No new assumption is imposed on the original setup.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalMetricJets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndParameterGeometry
open NativeOrbifoldBaseDifferential NativeRiemannianParameterGram
open NativeNormalCoverMetricRegularity NativeNormalCoverMetricGram
open NativeNormalCoverMetricBounds NativeTranslatedCoverGradient

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
/-- Equality is local for the genuine derivative-defined metric Gram,
not merely an equality of an auxiliary smooth extension at one point. -/
theorem actualTranslatedNormalMetric_germ
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈
      actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val) :
    actualParameterGram S.completion S.metricData.metric
        (nativeTranslatedCoverBase S side anchor c hc q₀ s) =ᶠ[𝓝 z.val]
      actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let f := coverBaseExtension S.bundle (S.atlas.charts s) q₀
  have hf : ContinuousAt f z.val :=
    (coverBaseExtension_contMDiffAt S.bundle (S.atlas.charts s) q₀ z).continuousAt
  have hval : ContinuousAt (fun y => (f y).val) z.val :=
    continuous_subtype_val.continuousAt.comp hf
  have hend' : (f z.val).val ∈ actualEndOpen S.completion side := by
    simpa only [f, coverBaseExtension_apply] using hend
  have ht' : 1 < actualAttachedTime d (f z.val).val := by
    simpa only [f, coverBaseExtension_apply] using ht
  have he := hval.eventually ((actualEndOpen S.completion side).isOpen.mem_nhds hend')
  have htime := ((actualAttachedTime_continuous d).continuousAt.comp hval).eventually
    (Ioi_mem_nhds ht')
  filter_upwards [(S.atlas.charts s).offAxis_open.mem_nhds z.property, he, htime]
    with y hy hey hty
  let yy : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨y, hy⟩
  have hfy : f y = coverPoint nu (S.atlas.charts s).chart yy :=
    coverBaseExtension_apply S.bundle (S.atlas.charts s) q₀ yy
  have hey' : (coverPoint nu (S.atlas.charts s).chart yy).val ∈
      actualEndOpen S.completion side := by
    change (f y).val ∈ actualEndOpen S.completion side at hey
    rwa [hfy] at hey
  have hty' : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart yy).val := by
    change 1 < actualAttachedTime d (f y).val at hty
    rwa [hfy] at hty
  exact nativeTranslatedCoverBase_gram_eq S hS side anchor c hc q₀ s yy hey' hty'

/-- `false` selects the metric and `true` its genuine matrix inverse.
Both are the already constructed full-cover coefficients. -/
def actualFullNormalMetricCoefficient (s : Completion.Surface d)
    (inverse : Bool) (i j : Fin 4) (z : Model 4) : ℝ :=
  if inverse then
    (actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z)⁻¹ i j
  else
    actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z i j

/-- The coefficient is taken from the actual differential of the
translated physical map, with the SAME original physical metric. -/
def actualTranslatedNormalMetricCoefficient
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (inverse : Bool) (i j : Fin 4) (z : Model 4) : ℝ :=
  let g := actualParameterGram S.completion S.metricData.metric
    (nativeTranslatedCoverBase S side anchor c hc q₀ s) z
  if inverse then g⁻¹ i j else g i j

include hS in
theorem actualFullNormalMetricCoefficient_contDiff (s : Completion.Surface d)
    (inverse : Bool) (i j : Fin 4) :
    ContDiff ℝ ∞ (actualFullNormalMetricCoefficient S s inverse i j) := by
  cases inverse
  · exact actualCoverMetricGram_coefficient_contDiff nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s) i j
  · exact actualCoverInverseMetric_coefficient_contDiff nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s) i j

include hS in
/-- Every coordinate derivative of the literal translated metric or
inverse metric equals the SAME full-cover derivative at the base point.
No derivative of a chosen translated atlas chart is postulated. -/
theorem actualTranslatedNormalMetric_iteratedFDeriv
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈
      actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (inverse : Bool) (i j : Fin 4) (k : ℕ) :
    iteratedFDeriv ℝ k
        (actualTranslatedNormalMetricCoefficient S side anchor c hc q₀ s inverse i j) z.val =
      iteratedFDeriv ℝ k (actualFullNormalMetricCoefficient S s inverse i j) z.val := by
  have h := actualTranslatedNormalMetric_germ S hS side anchor c hc q₀ s z hend ht
  have hcoef : actualTranslatedNormalMetricCoefficient S side anchor c hc q₀ s inverse i j
      =ᶠ[𝓝 z.val] actualFullNormalMetricCoefficient S s inverse i j := by
    filter_upwards [h] with y hy
    simp only [actualTranslatedNormalMetricCoefficient, actualFullNormalMetricCoefficient, hy]
  exact (hcoef.iteratedFDeriv ℝ k).eq_of_nhds

include hS in
/-- A compact full-cover patch fixes bounds for all metric and inverse
metric derivatives through any given finite order. The patch may meet
the axis, where the SAME full-cover metric is smooth and positive. -/
theorem actualFullNormalMetric_compact_jet_bound
    (s : Completion.Surface d) (Q : Set (Model 4)) (hQ : IsCompact Q) (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (k : ℕ), k ≤ N → ∀ (inverse : Bool) (i j : Fin 4),
      ∀ z ∈ Q, ‖iteratedFDeriv ℝ k
        (actualFullNormalMetricCoefficient S s inverse i j) z‖ ≤ B := by
  let I := Fin (N+1) × Bool × Fin 4 × Fin 4
  have hbound : ∀ p : I, ∃ M : ℝ, ∀ z ∈ Q,
      ‖iteratedFDeriv ℝ p.1.val
        (actualFullNormalMetricCoefficient S s p.2.1 p.2.2.1 p.2.2.2) z‖ ≤ M := by
    intro p
    have hcont := actualFullNormalMetricCoefficient_contDiff S hS s p.2.1 p.2.2.1 p.2.2.2
    exact hQ.exists_bound_of_continuousOn
      (hcont.continuous_iteratedFDeriv (by simp)).continuousOn
  choose M hM using hbound
  obtain ⟨B, hB⟩ := Finite.bddAbove_range M
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro k hk inverse i j z hz
  let p : I := (⟨k, Nat.lt_succ_of_le hk⟩, inverse, i, j)
  exact (hM p z hz).trans ((hB (Set.mem_range_self p)).trans (le_max_right _ _))

include hS in
/-- The constants are fixed before the end side, every outward shift,
both harmless anchors, and every genuine source point. This supplies
the geometry part of higher-order local elliptic estimates on translated
patches; it supplies no estimate for the actual curvature Bessel norm. -/
theorem actualTranslatedNormalMetric_uniform_jet_bound
    (s : Completion.Surface d) (Q : Set (Model 4)) (hQ : IsCompact Q) (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (side : Bool) (anchor : endSource (G := S.completion) side)
      (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
      (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
      z.val ∈ Q →
      (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side →
      1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val →
      ∀ (k : ℕ), k ≤ N → ∀ (inverse : Bool) (i j : Fin 4),
        ‖iteratedFDeriv ℝ k
          (actualTranslatedNormalMetricCoefficient S side anchor c hc q₀ s inverse i j) z.val‖ ≤ B := by
  obtain ⟨B, hB, hbound⟩ := actualFullNormalMetric_compact_jet_bound S hS s Q hQ N
  refine ⟨B, hB, ?_⟩
  intro side anchor c hc q₀ z hz hend ht k hk inverse i j
  rw [actualTranslatedNormalMetric_iteratedFDeriv S hS side anchor c hc q₀ s z hend ht]
  exact hbound k hk inverse i j z.val hz

#print axioms actualTranslatedNormalMetric_germ
#print axioms actualTranslatedNormalMetric_iteratedFDeriv
#print axioms actualFullNormalMetric_compact_jet_bound
#print axioms actualTranslatedNormalMetric_uniform_jet_bound

end KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalMetricJets
end
