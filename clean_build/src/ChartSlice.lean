import RowRestriction
import ScaleChart

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P053

private theorem cross_integral {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (h f g : Z → ℝ) (hh : Integrable h μ) (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ z, h z - f z - g z ∂μ) = (∫ z, h z ∂μ) - (∫ z, f z ∂μ) - ∫ z, g z ∂μ := by
  have ht : Integrable (fun z => h z - f z) μ := hh.sub hf
  rw [integral_sub ht hg, integral_sub hh hf]

private theorem cross_mass {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f g h : Z → V) (he : ∀ z, h z = f z + g z)
    (hf : Integrable (fun z => ‖f z‖ ^ 2) μ) (hg : Integrable (fun z => ‖g z‖ ^ 2) μ)
    (hh : Integrable (fun z => ‖h z‖ ^ 2) μ) :
    2 * (∫ z, inner ℝ (f z) (g z) ∂μ) =
      (∫ z, ‖h z‖ ^ 2 ∂μ) - (∫ z, ‖f z‖ ^ 2 ∂μ) - ∫ z, ‖g z‖ ^ 2 ∂μ := by
  rw [← integral_const_mul, ← cross_integral μ _ _ _ hh hf hg]
  apply integral_congr_ae
  filter_upwards with z
  simp only [he, norm_add_sq_real]
  ring

variable {M : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  (A : NativeAtlasData M) (i : A.Chart) (μ : Measure M) (ρ : A.Model → ℝ)
  {E H V : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (u : E →ₗ[ℝ] H) (f : E → A.Model → V) (D : E → M → ℝ)

local notation "ν" => (volume.restrict (A.domain i))
local notation "W" => (A.projection i '' A.domain i)

theorem chart_slice
    (hr : ContinuousOn ρ (A.domain i)) (hp : ∀ z ∈ A.domain i, 0 ≤ ρ z)
    (hm : Measure.map (A.projection i) (NativeChartMeasure.coordinateMeasure A i ρ) =
      μ.restrict W)
    (ha : AEMeasurable (A.projection i) (NativeChartMeasure.coordinateMeasure A i ρ))
    (hd : DenseRange u)
    (hl : ∀ s t : E, ∀ c : ℝ, ∀ z, f (s + c • t) z = f s z + c • f t z)
    (hc : ∀ s, AEStronglyMeasurable (f s) ν) (hi : ∀ s, Integrable (D s) μ)
    (hn : ∀ s z, 0 ≤ D s z) (he : ∀ s, ‖u s‖ ^ 2 = ∫ p, D s p ∂μ)
    (hq : ∀ s, ∀ z ∈ A.domain i, ‖f s z‖ ^ 2 = ρ z * D s (A.projection i z)) :
    ∃ R : H →L[ℝ] Lp V 2 ν, ‖R‖ ≤ 1 ∧ (∀ s, (R (u s) : A.Model → V) =ᵐ[ν] f s) ∧
      (∀ s (w : Lp V 2 ν), inner ℝ (u s) (R.adjoint w) =
        ∫ z in A.domain i, inner ℝ (f s z) (w z)) ∧
      ∀ s t, (∀ y ∉ W, D (s+t) y = D s y ∧ D t y = 0) →
        inner ℝ (u s) (u t) = ∫ z in A.domain i, inner ℝ (f s z) (f t z) := by
  have mass := fun s => chart_unit A i μ ρ hr hp hm ha (f s) (D s) (hi s) (hq s)
  have bound (s : E) : ∫ z in A.domain i, ‖f s z‖ ^ 2 ≤ ‖u s‖ ^ 2 := by
    rw [(mass s).2,he s]
    exact setIntegral_le_integral (hi s) (Eventually.of_forall (hn s))
  obtain ⟨R,hR,hf,hp'⟩ := row_restriction ν u f hd hl hc (fun s => (mass s).1) bound
  refine ⟨R,hR,hf,hp',?_⟩
  intro s t hz
  have hv : ∀ z, f (s+t) z = f s z + f t z := by
    simpa only [one_smul] using hl s t 1
  have h := cross_mass ν (f s) (f t) (f (s+t)) hv (mass s).1 (mass t).1 (mass (s+t)).1
  have HH : (∫ y in W, D (s+t) y ∂μ) - (∫ y in W, D s y ∂μ) - (∫ y in W, D t y ∂μ) =
      (∫ y, D (s+t) y ∂μ) - (∫ y, D s y ∂μ) - (∫ y, D t y ∂μ) := by
    have hh : (∫ y in W, D (s+t) y - D s y - D t y ∂μ) =
        (∫ y, D (s+t) y - D s y - D t y ∂μ) := by
      rw [← setIntegral_univ (f := fun y => D (s+t) y - D s y - D t y) (μ := μ)]
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
      intro y hy
      obtain ⟨a,b⟩ := hz y hy.2
      simp [a,b]
    rw [cross_integral _ _ _ _ (hi (s+t)).restrict (hi s).restrict (hi t).restrict,
      cross_integral μ _ _ _ (hi (s+t)) (hi s) (hi t)] at hh
    exact hh
  rw [(mass (s+t)).2,(mass s).2,(mass t).2,HH,←he,←he,←he,map_add,norm_add_sq_real] at h
  linarith only [h]

#print axioms chart_slice
end Knot036.Chart
end
