import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I06
noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I06956V2
set_option linter.unusedSectionVars false
open NativeChartLocalization
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
    {A : NativeAtlasData M} {V : A.Chart → Type v}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    {B : NativeAdjointData A V} {H : NativeHodgeTwoData A V} {g : NativeMetricData A}
    (D : I06Data A V B H g)
def source (R1 : NativeOrderedTensorData A V B 1) (i : A.Chart) :=
  sourceLocalizationLinearMap R1 i (I06.density D i) (D.sourceFrame i)
def target (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (i : A.Chart) :=
  targetLocalizationLinearMap R0 Ra H g i (I06.density D i) (D.targetFrame i)
theorem source_inverse (R1 : NativeOrderedTensorData A V B 1)
    (i : A.Chart) (s : ActualNativeCores.Source A V B R1) (x : A.domain i) :
    unlocalizeFibre (I06.density D i x) (D.sourceFrame i x) (source D R1 i s x) = s.val i x :=
  sourceCoreLocalization_inverse R1 i _ _ s x (I06956.metricDensity_positive g i x x.property)
theorem target_inverse (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (i : A.Chart)
    (s : ActualNativeCores.Target A V B Ra H R0) (x : A.domain i) :
    unlocalizeFibre (I06.density D i x) (D.targetFrame i x) (target D R0 Ra i s x) =
      targetCoreValue R0 Ra H g i s x :=
  targetCoreLocalization_inverse R0 Ra H g i _ _ s x (I06956.metricDensity_positive g i x x.property)
theorem density_original : I06.density D = NativeChartWeakJets.nativeMetricDensity g := rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.I06956V2
