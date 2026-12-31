import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Literal zero extension from a restricted L2 measure, and bounded indicator
transport when the target restricted measure is dominated by the source.
All maps retain the actual measurable indicator representative. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set Filter MeasureTheory
open scoped ENNReal

namespace KnotHolonomy.Dots.Development.FixedConeBridge
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]

private def restrictedIndicatorValue (mu : Measure X) {s : Set X} (hs : MeasurableSet s)
    (u : Lp V 2 (mu.restrict s)) : Lp V 2 mu :=
  ((memLp_indicator_iff_restrict hs).mpr (Lp.memLp u)).toLp (s.indicator u)

private theorem restrictedIndicatorValue_ae (mu : Measure X) {s : Set X} (hs : MeasurableSet s)
    (u : Lp V 2 (mu.restrict s)) :
    restrictedIndicatorValue mu hs u =ᵐ[mu] s.indicator u :=
  MemLp.coeFn_toLp _

variable [NormedSpace ℝ V]

/-- The exact isometric zero extension of a restricted-measure L2 class. -/
def restrictedIndicatorL2 (mu : Measure X) {s : Set X} (hs : MeasurableSet s) :
    Lp V 2 (mu.restrict s) →ₗᵢ[ℝ] Lp V 2 mu where
  toFun := restrictedIndicatorValue mu hs
  map_add' u v := by
    apply Lp.ext
    have hi := (ae_eq_restrict_iff_indicator_ae_eq hs).mp (Lp.coeFn_add u v)
    filter_upwards [restrictedIndicatorValue_ae mu hs (u+v),
      restrictedIndicatorValue_ae mu hs u,restrictedIndicatorValue_ae mu hs v,
      Lp.coeFn_add (restrictedIndicatorValue mu hs u) (restrictedIndicatorValue mu hs v),hi]
        with x huv hu hv hsum hi
    rw [huv,hsum,Pi.add_apply,hu,hv,hi]
    by_cases hx : x ∈ s <;> simp [hx]
  map_smul' c u := by
    apply Lp.ext
    have hi := (ae_eq_restrict_iff_indicator_ae_eq hs).mp (Lp.coeFn_smul c u)
    filter_upwards [restrictedIndicatorValue_ae mu hs (c • u),
      restrictedIndicatorValue_ae mu hs u,Lp.coeFn_smul c (restrictedIndicatorValue mu hs u),hi]
        with x hcu hu hsmul hi
    simp only [RingHom.id_apply]
    rw [hcu,hsmul,Pi.smul_apply,hu,hi]
    by_cases hx : x ∈ s <;> simp [hx]
  norm_map' u := by
    change ‖((memLp_indicator_iff_restrict hs).mpr (Lp.memLp u)).toLp (s.indicator u)‖ = ‖u‖
    rw [Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict hs,Lp.norm_def]

theorem restrictedIndicatorL2_ae (mu : Measure X) {s : Set X} (hs : MeasurableSet s)
    (u : Lp V 2 (mu.restrict s)) :
    restrictedIndicatorL2 mu hs u =ᵐ[mu] s.indicator u :=
  restrictedIndicatorValue_ae mu hs u

/-- A genuine indicator transport, derived from a proved measure bound. -/
def measureIndicatorL2 (mu nu : Measure X) {s : Set X} (hs : MeasurableSet s)
    {c : ℝ≥0∞} (hc : c ≠ ∞) (h : mu.restrict s ≤ c • nu) :
    Lp V 2 nu →L[ℝ] Lp V 2 mu :=
  (restrictedIndicatorL2 mu hs).toContinuousLinearMap.comp (Lp.LpToLpOfMeasureLeSMul hc h)

theorem measureIndicatorL2_ae (mu nu : Measure X) {s : Set X} (hs : MeasurableSet s)
    {c : ℝ≥0∞} (hc : c ≠ ∞) (h : mu.restrict s ≤ c • nu) (u : Lp V 2 nu) :
    measureIndicatorL2 mu nu hs hc h u =ᵐ[mu] s.indicator u := by
  exact (restrictedIndicatorL2_ae mu hs (Lp.LpToLpOfMeasureLeSMul hc h u)).trans
    ((ae_eq_restrict_iff_indicator_ae_eq hs).mp (Lp.coeFn_LpToLpOfMeasureLeSMul hc h u))

theorem measureIndicatorL2_apply_norm_le (mu nu : Measure X) {s : Set X} (hs : MeasurableSet s)
    {c : ℝ≥0∞} (hc : c ≠ ∞) (h : mu.restrict s ≤ c • nu) (u : Lp V 2 nu) :
    ‖measureIndicatorL2 mu nu hs hc h u‖ ≤ c.toReal ^ (1 / (2 : ℝ≥0∞)).toReal * ‖u‖ := by
  change ‖restrictedIndicatorL2 mu hs (Lp.LpToLpOfMeasureLeSMul hc h u)‖ ≤ _
  rw [LinearIsometry.norm_map]
  let T : Lp V 2 nu →L[ℝ] Lp V 2 (mu.restrict s) := Lp.LpToLpOfMeasureLeSMul hc h
  have h1 : ‖T u‖ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
  have h2 : ‖T‖ ≤ c.toReal ^ (1 / (2 : ℝ≥0∞)).toReal :=
    Lp.norm_LpToLpOfMeasureLeSMul_le (E := V) (p := 2) hc h
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg u))

theorem measureIndicatorL2_norm_le (mu nu : Measure X) {s : Set X} (hs : MeasurableSet s)
    {c : ℝ≥0∞} (hc : c ≠ ∞) (h : mu.restrict s ≤ c • nu) :
    ‖(measureIndicatorL2 mu nu hs hc h : Lp V 2 nu →L[ℝ] Lp V 2 mu)‖ ≤
      c.toReal ^ (1 / (2 : ℝ≥0∞)).toReal :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (by positivity) _) fun u =>
    measureIndicatorL2_apply_norm_le mu nu hs hc h u

end KnotHolonomy.Dots.Development.FixedConeBridge
