import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11CanonicalTypedStars
noncomputable section
set_option autoImplicit false
open Set Function Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem exterior_ray {K : Set E} (hs : StarConvex ℝ 0 K) {x : E} (hx : x ∉ K) {a : ℝ} (ha : 1 ≤ a) :
    a • x ∉ K := by
  intro h
  have p : 0 < a := by linarith
  have hi : 0 ≤ a⁻¹ := inv_nonneg.mpr p.le
  have hi' : a⁻¹ ≤ 1 := (inv_le_one₀ p).2 ha
  have hh := hs h (sub_nonneg.mpr hi') hi (show 1-a⁻¹+a⁻¹ = 1 by ring)
  apply hx
  simpa [smul_smul,p.ne'] using hh
def radialFactor (R t : ℝ) (x : E) : ℝ := 1-t+t*(R/‖x‖)
def radialPath (R t : ℝ) (x : E) : E := radialFactor R t x • x
theorem radial_stays_out {K : Set E} (hs : StarConvex ℝ 0 K) (h0 : (0:E) ∈ K)
    {R : ℝ} (Rp : 0 < R) (bound : ∀ y ∈ K,‖y‖ < R) {x : E} (hx : x ∉ K)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : radialPath R t x ∉ K := by
  have xn : 0 < ‖x‖ := norm_pos_iff.mpr (fun h => hx (h ▸ h0))
  have eq : radialFactor R t x * ‖x‖ = (1-t)*‖x‖+t*R := by
    unfold radialFactor; field_simp <;> ring
  by_cases inside : ‖x‖ ≤ R
  · apply exterior_ray hs hx
    have h := mul_nonneg ht.1 (sub_nonneg.mpr inside)
    nlinarith [eq]
  · have h := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (le_of_not_ge inside))
    have high : R ≤ radialFactor R t x * ‖x‖ := by nlinarith [eq]
    have hf : 0 ≤ radialFactor R t x := nonneg_of_mul_nonneg_left (Rp.le.trans high) xn
    intro bad
    have e := bound _ bad
    rw [radialPath,norm_smul,Real.norm_eq_abs,abs_of_nonneg hf] at e
    linarith
#print axioms radial_stays_out
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
