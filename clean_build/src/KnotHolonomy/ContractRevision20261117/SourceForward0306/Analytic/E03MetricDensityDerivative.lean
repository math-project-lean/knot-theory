import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03MetricDensity
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff ENNReal
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeChartWeakJets
open NativeFiniteJets NativeCompactTestStages NativeEuclideanL2 NativeWeakJetFaithfulness NativeCompactMultipliers
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {q : ℕ}
variable (R : NativeOrderedTensorData A V B q) (g : NativeMetricData A)
  (i : A.Chart) (w : Fin q → A.Model)
  (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)

/-- The density derivative term is NOT omitted in the weighted native
connection expression. g is the explicit NativeMetricData argument here;
SOURCE/R013 metric and physical-mu instantiation are separate obligations. -/
theorem metricWeightedCoefficient_derivative (C : LocalConnectionCoefficients A V)
    (s : nativeChartStage R.toNativeLinearTransport i K) (v x : A.Model)
    (hx : x ∈ A.domain i) :
    fderiv ℝ (metricWeightedCoefficient R g i w K hK hKU s) x v =
      nativeMetricDensity g i x • nativeCovariantPrincipal R i w K C s v x +
      (fderiv ℝ (nativeMetricDensity g i) x v) • nativeColourReadout B i w (s.val.val i x) := by
  have hρ := ((nativeMetricDensity_smooth g i).contDiffAt ((A.domain_open i).mem_nhds hx)).differentiableAt (by simp)
  have hf := (coefficientField_smooth R i w 1 K hK hKU s).differentiable (by simp) x
  have he := congrArg (fun L => L v) (hρ.hasFDerivAt.smul hf.hasFDerivAt).fderiv
  rw [nativeCovariantPrincipal_eq_derivative R i w K hK hKU]
  change fderiv ℝ (nativeMetricDensity g i • coefficientField R i w 1 K hK hKU s) x v = _
  simpa only [metricWeightedCoefficient, Pi.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    coefficientField_value, one_smul] using he

end NativeChartWeakJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.metricWeightedCoefficient_derivative
