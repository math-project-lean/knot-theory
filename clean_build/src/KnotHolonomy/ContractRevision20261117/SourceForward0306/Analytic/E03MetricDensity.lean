import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03NativeCovariantIBP
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff ENNReal
open MeasureTheory
open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeChartWeakJets
open NativeFiniteJets NativeCompactTestStages NativeEuclideanL2 NativeWeakJetFaithfulness NativeCompactMultipliers NativeMollifiers
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}

/-- Actual positive metric chart density. No equality to the separately
specified original physical measure is asserted in this definition. -/
def nativeMetricDensity (g : NativeMetricData A) (i : A.Chart) (x : A.Model) : ℝ :=
  Real.sqrt (metricGram (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis (g.tensor i x)).det

theorem nativeMetricDensity_pos (g : NativeMetricData A) (i : A.Chart)
    (x : A.Model) (hx : x ∈ A.domain i) : 0 < nativeMetricDensity g i x := by
  apply Real.sqrt_pos.mpr
  exact metricGram_det_pos _ _ (g.symmetric i x hx) (g.positive i x hx)

theorem nativeMetricDensity_smooth (g : NativeMetricData A) (i : A.Chart) :
    ContDiffOn ℝ ∞ (nativeMetricDensity g i) (A.domain i) := by
  apply (Geometry.GG37.nativeGramDet_smooth A g i).sqrt
  intro x hx
  exact ne_of_gt (metricGram_det_pos _ _ (g.symmetric i x hx) (g.positive i x hx))

theorem nativeMetricDensity_square (g : NativeMetricData A) (i : A.Chart)
    (x : A.Model) (hx : x ∈ A.domain i) :
    nativeMetricDensity g i x ^ 2 =
      (metricGram (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis (g.tensor i x)).det :=
  Real.sq_sqrt (le_of_lt (metricGram_det_pos _ _ (g.symmetric i x hx) (g.positive i x hx)))

variable {V : A.Chart → Type v} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {q : ℕ}
variable (R : NativeOrderedTensorData A V B q) (g : NativeMetricData A)
  (i : A.Chart) (w : Fin q → A.Model)
  (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)

def metricWeightedCoefficient (s : nativeChartStage R.toNativeLinearTransport i K) (x : A.Model) : NativeE 3 :=
  nativeMetricDensity g i x • coefficientField R i w 1 K hK hKU s x

theorem metricWeightedCoefficient_smooth (s : nativeChartStage R.toNativeLinearTransport i K) :
    ContDiff ℝ ∞ (metricWeightedCoefficient R g i w K hK hKU s) := by
  apply contDiff_of_compact_inside (A.domain_open i) hK hKU
  · exact (nativeMetricDensity_smooth g i).smul
      (coefficientField_smooth R i w 1 K hK hKU s).contDiffOn
  · intro x hx
    change nativeMetricDensity g i x • (1 • nativeColourReadout B i w (s.val.val i x)) = 0
    rw [s.property.1 x hx, map_zero, smul_zero, smul_zero]

/-- The literal constructed metric density times native coefficient has
volume IBP by actual smoothness and compact tests. Physical-mu matching and
the weighted connection adjoint remain separate, not added assumptions. -/
theorem metricWeightedCoefficient_volume_ibp
    (s : nativeChartStage R.toNativeLinearTransport i K) (v : A.Model)
    (φ : compactTests A.dimension 3) :
    (∫x, inner ℝ (fderiv ℝ (metricWeightedCoefficient R g i w K hK hKU s) x v) (φ.val x)) =
      -(∫x, inner ℝ (nativeMetricDensity g i x • nativeColourReadout B i w (s.val.val i x))
        ((directionalCompactTest A.dimension 3 v φ).val x)) := by
  simpa only [metricWeightedCoefficient, coefficientField_value, one_smul] using
    smooth_compact_directional_ibp A.dimension 3 (metricWeightedCoefficient R g i w K hK hKU s)
      (metricWeightedCoefficient_smooth R g i w K hK hKU s) v φ

end NativeChartWeakJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.nativeMetricDensity_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.metricWeightedCoefficient_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.metricWeightedCoefficient_volume_ibp
