import I06956ActualMetricProjection
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I06
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I06956
open NativeChartLocalization
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
    {A : NativeAtlasData M} {V : A.Chart → Type v}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (B : NativeAdjointData A V) (H : NativeHodgeTwoData A V) (g : NativeMetricData A)
    (i : A.Chart) {N : ℕ}
    (frame : ∀ x : A.domain i, genuineTargetFibre H g B i x ≃L[ℝ] EuclideanSpace ℝ (Fin N))
/-- Canonical ambient readout of the SUPPLIED actual variable SD frame.
Existence and restriction are constructed, not an extra extension input.
Smoothness of this varying frame readout is deliberately NOT inferred
from the pointwise CLE type alone. -/
def canonicalTargetReadout (x : A.domain i)
    (v : V i × NativeAlternating A.dimension 2 (V i)) : EuclideanSpace ℝ (Fin N) :=
  frame x (v.1, ⟨positiveProjection H i x v.2,
    positiveProjection_fixed H i x x.property v.2⟩)
omit [T2Space M] in
theorem canonicalTargetReadout_restrict (x : A.domain i)
    (v : genuineTargetFibre H g B i x) :
    canonicalTargetReadout B H g i frame x (v.1,v.2.val) = frame x v := by
  unfold canonicalTargetReadout
  congr 1
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact positiveProjection_readback H i x v.2.val v.2.property
/- Actual core localization with the original g-density and canonical
readout of the very same supplied frame. -/
omit [T2Space M] in
theorem actual_metric_target_formula (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2)
    (s : ActualNativeCores.Target A V B Ra H R0) (x : A.domain i) :
    targetCoreLocalization R0 Ra H g i (metricDensity g i) frame s x =
      Real.sqrt (metricDensity g i x) • canonicalTargetReadout B H g i frame x
        ((s.1.val i x) Fin.elim0, s.2.val.val i x) := by
  have e := canonicalTargetReadout_restrict B H g i frame x
    (targetCoreValue R0 Ra H g i s x)
  change canonicalTargetReadout B H g i frame x
    ((s.1.val i x) Fin.elim0, s.2.val.val i x) = _ at e
  rw [e]; rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.I06956
