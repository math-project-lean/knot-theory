import Selected1044NativeMetric
import Selected1045FullSeamJets
noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
universe u
/-- Thin generic packaging only. Actual suppliers remain1044/1045. -/
structure Prescribed1047Metric {M : Type u} [TopologicalSpace M]
 (A : NativeAtlasData M)
 (T : A.Chart → A.Model → A.Model →L[ℝ] A.Model →L[ℝ] ℝ)
 (P : A.Arrow → A.Model → A.Model →L[ℝ] A.Model →L[ℝ] ℝ) where
 metric : NativeMetricData A
 actualTensor : metric.tensor = T
 seamSmooth : ∀ a, ContDiffOn ℝ ∞ (P a) (A.arrowDomain a)
 seamJets : ∀ a z, z ∈ A.arrowDomain a → ∀ r : ℕ,
  iteratedFDeriv ℝ r (P a) z = iteratedFDeriv ℝ r (metric.tensor (A.sourceChart a)) z
end KnotHolonomy.ContractRevision20261117.SourceForward0306
