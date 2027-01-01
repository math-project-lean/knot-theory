import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03MetricCompactBounds
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff ENNReal
open MeasureTheory Filter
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

/-- Literal half-density representation: its norm-square integrates rho times
coefficient norm-square. This is not an identification with physical mu. -/
def halfDensityCoefficient (s : nativeChartStage R.toNativeLinearTransport i K) (x : A.Model) : NativeE 3 :=
  Real.sqrt (nativeMetricDensity g i x) • coefficientField R i w 1 K hK hKU s x

theorem halfDensityCoefficient_smooth (s : nativeChartStage R.toNativeLinearTransport i K) :
    ContDiff ℝ ∞ (halfDensityCoefficient R g i w K hK hKU s) := by
  apply contDiff_of_compact_inside (A.domain_open i) hK hKU
  · exact ((nativeMetricDensity_smooth g i).sqrt (fun x hx => ne_of_gt (nativeMetricDensity_pos g i x hx))).smul
      (coefficientField_smooth R i w 1 K hK hKU s).contDiffOn
  · intro x hx
    change Real.sqrt (nativeMetricDensity g i x) • (1 • nativeColourReadout B i w (s.val.val i x)) = 0
    rw [s.property.1 x hx, map_zero, smul_zero, smul_zero]

theorem halfDensityCoefficient_compact (s : nativeChartStage R.toNativeLinearTransport i K) :
    HasCompactSupport (halfDensityCoefficient R g i w K hK hKU s) := by
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hn
  apply hx
  change Real.sqrt (nativeMetricDensity g i x) • (1 • nativeColourReadout B i w (s.val.val i x)) = 0
  rw [s.property.1 x hn, map_zero, smul_zero, smul_zero]

def ordinaryCoefficientL2 (s : nativeChartStage R.toNativeLinearTransport i K) : ChartL2 A.dimension 3 :=
  ((coefficientField_smooth R i w 1 K hK hKU s).continuous.memLp_of_hasCompactSupport
    (coefficientField_compact R i w 1 K hK hKU s)).toLp (coefficientField R i w 1 K hK hKU s)

def weightedCoefficientL2 (s : nativeChartStage R.toNativeLinearTransport i K) : ChartL2 A.dimension 3 :=
  ((halfDensityCoefficient_smooth R g i w K hK hKU s).continuous.memLp_of_hasCompactSupport
    (halfDensityCoefficient_compact R g i w K hK hKU s)).toLp (halfDensityCoefficient R g i w K hK hKU s)

theorem ordinaryCoefficientL2_ae (s : nativeChartStage R.toNativeLinearTransport i K) :
    (ordinaryCoefficientL2 R i w K hK hKU s : A.Model → NativeE 3) =ᵐ[volume]
      coefficientField R i w 1 K hK hKU s := MemLp.coeFn_toLp _

theorem weightedCoefficientL2_ae (s : nativeChartStage R.toNativeLinearTransport i K) :
    (weightedCoefficientL2 R g i w K hK hKU s : A.Model → NativeE 3) =ᵐ[volume]
      halfDensityCoefficient R g i w K hK hKU s := MemLp.coeFn_toLp _

/-- One constructed constant works for every coefficient in the same compact
stage. Neither a desired norm bound nor an L2 identification is assumed. -/
theorem weightedCoefficientL2_norm_comparison :
    ∃C : ℝ, 0 < C ∧ ∀s : nativeChartStage R.toNativeLinearTransport i K,
      ‖weightedCoefficientL2 R g i w K hK hKU s‖ ≤ C * ‖ordinaryCoefficientL2 R i w K hK hKU s‖ ∧
      ‖ordinaryCoefficientL2 R i w K hK hKU s‖ ≤ C * ‖weightedCoefficientL2 R g i w K hK hKU s‖ := by
  obtain ⟨C,hC,hb⟩ := nativeMetricDensity_compact_bounds g i K hK hKU
  refine ⟨C,hC,?_⟩
  intro s
  have pointwise (x : A.Model) :
      ‖halfDensityCoefficient R g i w K hK hKU s x‖ ≤ C * ‖coefficientField R i w 1 K hK hKU s x‖ ∧
      ‖coefficientField R i w 1 K hK hKU s x‖ ≤ C * ‖halfDensityCoefficient R g i w K hK hKU s x‖ := by
    by_cases hx : x ∈ K
    · have hp := Real.sqrt_pos.mpr (nativeMetricDensity_pos g i x (hKU hx))
      have he : coefficientField R i w 1 K hK hKU s x =
          (Real.sqrt (nativeMetricDensity g i x))⁻¹ • halfDensityCoefficient R g i w K hK hKU s x := by
        simp only [halfDensityCoefficient, smul_smul, inv_mul_cancel₀ (ne_of_gt hp), one_smul]
      constructor
      · change ‖Real.sqrt (nativeMetricDensity g i x) • _‖ ≤ _
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hp.le]
        exact mul_le_mul_of_nonneg_right (hb x hx).2.2.2.1 (norm_nonneg _)
      · calc
          _ = (Real.sqrt (nativeMetricDensity g i x))⁻¹ * ‖halfDensityCoefficient R g i w K hK hKU s x‖ := by
            conv_lhs => rw [he]
            rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (le_of_lt (inv_pos.mpr hp))]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hb x hx).2.2.2.2 (norm_nonneg _)
    · have hz : coefficientField R i w 1 K hK hKU s x = 0 := by
        rw [coefficientField_value,s.property.1 x hx,map_zero,smul_zero]
      simp only [halfDensityCoefficient,hz,smul_zero,norm_zero,mul_zero,le_refl,and_self]
  constructor
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ordinaryCoefficientL2_ae R i w K hK hKU s,
      weightedCoefficientL2_ae R g i w K hK hKU s] with x ho hw
    rw [ho,hw]
    exact (pointwise x).1
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ordinaryCoefficientL2_ae R i w K hK hKU s,
      weightedCoefficientL2_ae R g i w K hK hKU s] with x ho hw
    rw [ho,hw]
    exact (pointwise x).2

end NativeChartWeakJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.halfDensityCoefficient_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.weightedCoefficientL2_norm_comparison
