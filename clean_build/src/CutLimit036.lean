import StripSum036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace Knot036.Tail

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem cut_integrable (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (r m : X → ℝ) (hr : Continuous r)
    (hk : ∀ t : ℝ, IsCompact {x | r x ≤ t}) (hm : Continuous m) (t : ℝ) :
    IntegrableOn m {x | r x ≤ t} μ :=
  hm.continuousOn.integrableOn_compact' (hk t) (measurableSet_le hr.measurable measurable_const)

/-- A continuous nonnegative density must vanish if all sufficiently large
sublevels have arbitrarily small mass. -/
theorem cut_limit (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
    (r m : X → ℝ) (hr : Continuous r) (hk : ∀ t : ℝ, IsCompact {x | r x ≤ t})
    (hm : Continuous m) (hp : ∀ x, 0 ≤ m x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      (∫ x in {x | r x ≤ t}, m x ∂μ) ≤ ε) :
    ∀ x, m x = 0 := by
  intro x
  by_contra hx
  let a := r x + 1
  let U : Set X := {y | r y ≤ a}
  let V : Set X := Function.support m ∩ {y | r y < a}
  have hV : IsOpen V := hm.isOpen_support.inter (isOpen_lt hr continuous_const)
  have hxV : x ∈ V := ⟨hx, by change r x < r x + 1; linarith⟩
  have hsub : V ⊆ Function.support m ∩ U := fun y hy => ⟨hy.1,show r y ≤ a from le_of_lt hy.2⟩
  have hVpos : 0 < μ V := IsOpen.measure_pos μ hV ⟨x, hxV⟩
  have hUpos : 0 < ∫ y in U, m y ∂μ :=
    (setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hp)
      (cut_integrable μ r m hr hk hm a)).2 (hVpos.trans_le (measure_mono hsub))
  obtain ⟨T, hT⟩ := h ((∫ y in U, m y ∂μ) / 2) (half_pos hUpos)
  let t := max T a
  have hUt : U ⊆ {y | r y ≤ t} := fun _ hy => le_trans hy (le_max_right T a)
  have hle : (∫ y in U, m y ∂μ) ≤ ∫ y in {y | r y ≤ t}, m y ∂μ :=
    setIntegral_mono_set (cut_integrable μ r m hr hk hm t) (Filter.Eventually.of_forall hp)
      (Filter.Eventually.of_forall hUt)
  have hbound := hle.trans (hT t (le_max_left T a))
  linarith

/-- A uniform upper bound on the masses of the compact sublevels gives
integrability on the whole space. -/
theorem cut_finite (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
    (r m : X → ℝ) (hr : Continuous r) (hk : ∀ t : ℝ, IsCompact {x | r x ≤ t})
    (hm : Continuous m) (hp : ∀ x, 0 ≤ m x) (C : ℝ)
    (h : ∀ t : ℝ, 1 ≤ t → (∫ x in {x | r x ≤ t}, m x ∂μ) ≤ C) :
    Integrable m μ := by
  let U (n : ℕ) : Set X := {x | r x ≤ (n : ℝ) + 1}
  have hmono : Monotone U := by
    intro i j hij x hx
    have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact le_trans hx (add_le_add hij' le_rfl)
  have hcover : (⋃ n, U n) = univ := by
    refine eq_univ_of_forall ?_
    intro x
    obtain ⟨n, hn⟩ := exists_nat_ge (r x)
    refine mem_iUnion.mpr ⟨n, ?_⟩
    change r x ≤ (n : ℝ) + 1
    linarith
  have hle (n : ℕ) : (∫⁻ x in U n, ENNReal.ofReal (m x) ∂μ) ≤ ENNReal.ofReal C := by
    have hi : IntegrableOn m (U n) μ := cut_integrable μ r m hr hk hm ((n : ℝ) + 1)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hp)]
    exact ENNReal.ofReal_le_ofReal (h ((n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
  have hb : (∫⁻ x, ENNReal.ofReal (m x) ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ x in ⋃ n, U n, ENNReal.ofReal (m x) ∂μ := by rw [hcover, setLIntegral_univ]
      _ = ⨆ n, ∫⁻ x in U n, ENNReal.ofReal (m x) ∂μ :=
        setLIntegral_iUnion_of_directed _ hmono.directed_le
      _ ≤ _ := iSup_le hle
  exact (lintegral_ofReal_ne_top_iff_integrable hm.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall hp)).mp (ne_top_of_lt (hb.trans_lt ENNReal.ofReal_lt_top))

#print axioms cut_limit
#print axioms cut_finite

end Knot036.Tail
