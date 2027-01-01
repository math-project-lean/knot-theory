import DG09965CompactFiniteBound
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal NNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG09965
/-- Finite Taylor cover + finite measurable disjointization + geometric
scale limit. This proof does NOT invoke the library critical-image null
or its countable approximation partition. -/
theorem compact_finite_critical_null {d:ℕ} (f:Coord d→Coord d)
    (U K:Set (Coord d)) (hU:IsOpen U) (hf:ContDiffOn ℝ 1 f U)
    (hK:IsCompact K) (hKU:K⊆U) (hz:∀x∈K,(fderiv ℝ f x).det=0) :
    volume (f '' K) = 0 := by
  have hfin : volume K ≠ ⊤ := ne_of_lt hK.measure_lt_top
  apply ENNReal.eq_zero_of_le_mul_pow (ε := (volume K).toNNReal)
    (r := ((1/2:ℝ≥0):ℝ≥0∞)) (by norm_num)
  intro n
  have hb := compact_finite_critical_bound f U K hU hf hK hKU hz
    ((1/2:ℝ≥0)^n) (pow_pos (by norm_num) n)
  simpa only [ENNReal.coe_pow, ENNReal.coe_toNNReal hfin, mul_comm] using hb
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG09965
