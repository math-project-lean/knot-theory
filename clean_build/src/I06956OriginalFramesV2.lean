import I06956NativeOverlapV2
import I06956CanonicalFrameReadback
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I06956V2
open NativeChartLocalization
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
    {A : NativeAtlasData M} {V : A.Chart → Type v}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    {B : NativeAdjointData A V} {H : NativeHodgeTwoData A V} {g : NativeMetricData A}
    (ns nt : A.Chart → ℕ)
    (fs : ∀ i, ∀ _x : A.domain i,
      NativeOrdered A.dimension 1 (V i) ≃L[ℝ] EuclideanSpace ℝ (Fin (ns i)))
    (ft : ∀ i, ∀ x : A.domain i,
      genuineTargetFibre H g B i x ≃L[ℝ] EuclideanSpace ℝ (Fin (nt i)))
theorem original_source_map (R1 : NativeOrderedTensorData A V B 1) (i : A.Chart) :
    source (I06.actual ns nt fs ft) R1 i =
      sourceLocalizationLinearMap R1 i (NativeChartWeakJets.nativeMetricDensity g i) (fs i) := rfl
theorem original_target_map (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (i : A.Chart) :
    target (I06.actual ns nt fs ft) R0 Ra i =
      targetLocalizationLinearMap R0 Ra H g i (NativeChartWeakJets.nativeMetricDensity g i) (ft i) := rfl
theorem original_target_coextension (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (i : A.Chart)
    (s : ActualNativeCores.Target A V B Ra H R0) (x : A.domain i) :
    target (I06.actual ns nt fs ft) R0 Ra i s x =
      Real.sqrt (I06956.metricDensity g i x) •
        I06956.canonicalTargetReadout B H g i (ft i) x
          ((s.1.val i x) Fin.elim0,s.2.val.val i x) :=
  I06956.actual_metric_target_formula B H g i (ft i) R0 Ra s x
end KnotHolonomy.ContractRevision20261117.SourceForward0306.I06956V2
