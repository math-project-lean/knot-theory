import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03MetricDensityDerivative
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff ENNReal
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeChartWeakJets
open NativeFiniteJets NativeCompactTestStages NativeEuclideanL2 NativeWeakJetFaithfulness NativeCompactMultipliers
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}

/-- Bounds are produced by compactness from the explicit metric, including
empty K. No quantitative lower bound is supplied as an extra input. -/
theorem nativeMetricDensity_compact_bounds (g : NativeMetricData A) (i : A.Chart)
    (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i) :
    ∃C : ℝ, 0 < C ∧ ∀x ∈ K,
      1/C ≤ nativeMetricDensity g i x ∧ nativeMetricDensity g i x ≤ C ∧
      (nativeMetricDensity g i x)⁻¹ ≤ C ∧
      Real.sqrt (nativeMetricDensity g i x) ≤ C ∧
      (Real.sqrt (nativeMetricDensity g i x))⁻¹ ≤ C := by
  let ρ := nativeMetricDensity g i
  have hp : ∀x ∈ A.domain i, 0 < ρ x := nativeMetricDensity_pos g i
  have hc : ContinuousOn ρ (A.domain i) := (nativeMetricDensity_smooth g i).continuousOn
  have hi : ContinuousOn (fun x => (ρ x)⁻¹) (A.domain i) := hc.inv₀ (fun x hx => ne_of_gt (hp x hx))
  have hs : ContinuousOn (fun x => Real.sqrt (ρ x)) (A.domain i) := Real.continuous_sqrt.comp_continuousOn hc
  have hsi : ContinuousOn (fun x => (Real.sqrt (ρ x))⁻¹) (A.domain i) :=
    hs.inv₀ (fun x hx => ne_of_gt (Real.sqrt_pos.mpr (hp x hx)))
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (((hc.add hi).add hs).add hsi |>.mono hKU)
  let C := |B|+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro x hx
  have hxpos := hp x (hKU hx)
  have hxinv : 0 ≤ (ρ x)⁻¹ := le_of_lt (inv_pos.mpr hxpos)
  have hspos := Real.sqrt_pos.mpr hxpos
  have hsinv : 0 ≤ (Real.sqrt (ρ x))⁻¹ := le_of_lt (inv_pos.mpr hspos)
  have hb := (le_abs_self (ρ x + (ρ x)⁻¹ + Real.sqrt (ρ x) + (Real.sqrt (ρ x))⁻¹)).trans
    ((by simpa only [Real.norm_eq_abs, Pi.add_apply] using hB x hx) : |ρ x + (ρ x)⁻¹ + Real.sqrt (ρ x) + (Real.sqrt (ρ x))⁻¹| ≤ B)
  have hBC : B ≤ C := by dsimp [C]; linarith [le_abs_self B]
  have hib : (ρ x)⁻¹ ≤ C := by linarith
  have hlo : 1/C ≤ ρ x := by
    apply (div_le_iff₀ hC).mpr
    have hm := mul_le_mul_of_nonneg_right hib (le_of_lt hxpos)
    rw [inv_mul_cancel₀ (ne_of_gt hxpos)] at hm
    nlinarith
  exact ⟨hlo,by linarith,hib,by linarith,by linarith⟩

end NativeChartWeakJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.nativeMetricDensity_compact_bounds
