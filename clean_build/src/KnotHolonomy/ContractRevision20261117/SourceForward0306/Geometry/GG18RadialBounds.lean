import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18NormalCircle
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.Family KnotNormalTwoFrame

def radialScale (r : ℝ) (t : unitInterval) (v : E2) : ℝ :=
  1-(t:ℝ)+(t:ℝ)*(r/‖v‖)

theorem radialScale_pos (r : ℝ) (hr : 0 < r) (t : unitInterval) (v : E2) (hv : v ≠ 0) :
    0 < radialScale r t v := by
  have hn := norm_pos_iff.mpr hv
  have hp := div_pos hr hn
  dsimp [radialScale]
  have h0 := t.property.1
  have h1 := t.property.2
  by_cases ht : (t:ℝ)=0
  · rw [ht]; norm_num
  · have hprod := mul_pos (lt_of_le_of_ne h0 (Ne.symm ht)) hp
    linarith

theorem radialScale_norm (r : ℝ) (hr : 0 < r) (t : unitInterval) (v : E2) (hv : v ≠ 0) :
    ‖radialScale r t v • v‖ = (1-(t:ℝ))*‖v‖+(t:ℝ)*r := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (radialScale_pos r hr t v hv)]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  dsimp [radialScale]
  field_simp
  <;> ring

theorem radialScale_stays_inside (r R : ℝ) (hr : 0 < r) (hrR : r < R)
    (t : unitInterval) (v : E2) (hv : v ≠ 0) (hR : ‖v‖ < R) :
    ‖radialScale r t v • v‖ < R := by
  rw [radialScale_norm r hr t v hv]
  have h0 := t.property.1
  have h1 := t.property.2
  have hA := mul_nonneg (sub_nonneg.mpr h1) (le_of_lt (sub_pos.mpr hR))
  have hB := mul_nonneg h0 (le_of_lt (sub_pos.mpr hrR))
  by_cases ht : (t:ℝ)=0
  · rw [ht]; simpa using hR
  · have hBpos := mul_pos (lt_of_le_of_ne h0 (Ne.symm ht)) (sub_pos.mpr hrR)
    nlinarith

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.radialScale_pos
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.radialScale_norm
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.radialScale_stays_inside
