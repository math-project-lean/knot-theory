import RowRestriction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 850000

open MeasureTheory Set Filter
open MeasureTheory.Lp
open scoped ENNReal

namespace Knot036.Chart
variable {Z E V H : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (μ : Measure Z) (U : Set Z)


def narrow : Lp V 2 μ →L[ℝ] Lp V 2 (μ.restrict U) :=
  LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by simpa using
    (Measure.restrict_le_self : (μ.restrict U) ≤ μ))

theorem narrow_ae (w : Lp V 2 μ) : (narrow μ U w : Z → V) =ᵐ[(μ.restrict U)] w :=
  coeFn_LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by simpa using
    (Measure.restrict_le_self : (μ.restrict U) ≤ μ)) w

theorem narrow_bound : ‖narrow (V := V) μ U‖ ≤ 1 := by
  simpa only [narrow, ENNReal.toReal_one,Real.one_rpow] using (norm_LpToLpOfMeasureLeSMul_le
    (E := V) (p := 2) (μ := (μ.restrict U)) (ν := μ) (c := 1) ENNReal.one_ne_top
      (by simpa using (Measure.restrict_le_self : (μ.restrict U) ≤ μ)))

variable (R : H →L[ℝ] Lp V 2 (μ.restrict U))

def synthesis : Lp V 2 μ →L[ℝ] H := R.adjoint.comp (narrow μ U)

theorem synthesis_bound (hR : ‖R‖ ≤ 1) : ‖synthesis μ U R‖ ≤ 1 := by
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_one₀ hR (norm_nonneg _) (narrow_bound μ U)

theorem synthesis_test (s : H) (w : Lp V 2 μ) (f g : Z → V)
    (hf : (R s : Z → V) =ᵐ[(μ.restrict U)] f) (hg : (w : Z → V) =ᵐ[(μ.restrict U)] g) :
    Integrable (fun z => inner ℝ (f z) (g z)) (μ.restrict U) ∧
      inner ℝ s (synthesis μ U R w) = ∫ z in U, inner ℝ (f z) (g z) ∂μ := by
  have he : (fun z => inner ℝ (R s z) (narrow μ U w z)) =ᵐ[(μ.restrict U)]
      (fun z => inner ℝ (f z) (g z)) := by
    filter_upwards [hf,(narrow_ae μ U w).trans hg] with z e e'
    rw [e,e']
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (R s) (narrow μ U w)).congr he,?_⟩
  change inner ℝ s (R.adjoint (narrow μ U w)) = _
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  exact integral_congr_ae he

theorem synthesis_id (u : E → H) (f : E → Z → V) (hd : DenseRange u)
    (hf : ∀ s, (R (u s) : Z → V) =ᵐ[(μ.restrict U)] f s)
    (w : Lp V 2 μ) (v : Z → V) (hv : (w : Z → V) =ᵐ[(μ.restrict U)] v)
    (t : E)
    (ha : ∀ s, inner ℝ (u s) (u t) = ∫ z in U, inner ℝ (f s z) (f t z) ∂μ)
    (hm : ∀ s, Integrable (fun z => inner ℝ (f s z) (v z)) (μ.restrict U) →
      (∫ z in U, inner ℝ (f s z) (f t z) ∂μ) = ∫ z in U, inner ℝ (f s z) (v z) ∂μ) :
    u t = synthesis μ U R w := by
  apply hd.eq_of_inner_right ℝ
  intro s
  have ht := synthesis_test μ U R (u s) w (f s) v (hf s) hv
  exact (ha s).trans ((hm s ht.1).trans ht.2.symm)

#print axioms narrow
#print axioms narrow_ae
#print axioms narrow_bound
#print axioms synthesis
#print axioms synthesis_bound
#print axioms synthesis_test
#print axioms synthesis_id
end Knot036.Chart
end
