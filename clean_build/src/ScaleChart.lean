import P053DeckPhysicalAdjoint
import P053NativeChartMeasure

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 850000

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace Knot036.Chart
universe u v

theorem density_transport {Z : Type u} [MeasurableSpace Z] (μ : Measure Z) (ρ f k : Z → ℝ)
    (hm : AEMeasurable ρ μ) (hp : ∀ᵐ z ∂μ, 0 ≤ ρ z)
    (he : ∀ᵐ z ∂μ, ρ z * f z = k z) :
    (Integrable f (μ.withDensity (fun z => ENNReal.ofReal (ρ z))) ↔ Integrable k μ) ∧
      (∫ z, f z ∂μ.withDensity (fun z => ENNReal.ofReal (ρ z))) = ∫ z, k z ∂μ := by
  let F : Z → ℝ≥0 := fun z => (ρ z).toNNReal
  have hF : AEMeasurable F μ := hm.real_toNNReal
  have hs : (fun z => F z • f z) =ᵐ[μ] k := by
    filter_upwards [hp,he] with z hz hk
    change (↑((ρ z).toNNReal) : ℝ) * f z = k z
    rwa [Real.coe_toNNReal _ hz]
  exact ⟨(integrable_withDensity_iff_integrable_smul₀ hF).trans (integrable_congr hs),
    (integral_withDensity_eq_integral_smul₀ hF f).trans (integral_congr_ae hs)⟩

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P053

variable {M : Type u} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  (A : NativeAtlasData M) (i : A.Chart) (μ : Measure M) (ρ : A.Model → ℝ)
  (hr : ContinuousOn ρ (A.domain i)) (hp : ∀ z ∈ A.domain i, 0 ≤ ρ z)
  (hm : Measure.map (A.projection i) (NativeChartMeasure.coordinateMeasure A i ρ) =
    μ.restrict (A.projection i '' A.domain i))
  (ha : AEMeasurable (A.projection i) (NativeChartMeasure.coordinateMeasure A i ρ))

include hr hp hm ha in
theorem chart_unit {V : Type v} [NormedAddCommGroup V]
    (f : A.Model → V) (E : M → ℝ)
    (hi : Integrable E μ)
    (h : ∀ z ∈ A.domain i, ‖f z‖ ^ 2 = ρ z * E (A.projection i z)) :
    Integrable (fun z => ‖f z‖ ^ 2) (volume.restrict (A.domain i)) ∧
    (∫ z in A.domain i, ‖f z‖ ^ 2) = ∫ p in A.projection i '' A.domain i, E p ∂μ := by
  let ν := NativeChartMeasure.coordinateMeasure A i ρ
  have hproj : Integrable E (Measure.map (A.projection i) ν) := by
    rw [show Measure.map (A.projection i) ν = _ from hm]
    exact hi.restrict
  have hm' := (A.domain_open i).measurableSet
  have hρ : AEMeasurable ρ (volume.restrict (A.domain i)) :=
    (hr.aestronglyMeasurable hm').aemeasurable
  have hT := density_transport (volume.restrict (A.domain i)) ρ
    (E ∘ A.projection i) (fun z => ‖f z‖ ^ 2)
    hρ ((ae_restrict_mem hm').mono hp) ((ae_restrict_mem hm').mono fun z hz => (h z hz).symm)
  refine ⟨hT.1.mp (hproj.comp_aemeasurable ha), hT.2.symm.trans ?_⟩
  rw [← hm]
  exact (integral_map ha hproj.aestronglyMeasurable).symm

#print axioms density_transport
#print axioms chart_unit
end Knot036.Chart
end
