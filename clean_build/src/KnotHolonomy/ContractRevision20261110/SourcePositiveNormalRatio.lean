import KnotHolonomy.Topology.ComplexLinearLocalWinding

/-! A positive actual normal differential and its quantitative error put
the literal nonlinear ratio in the fixed right half-plane. This retains
the same complex-linear coefficient; no orientation or branch is chosen
after the normal variable. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function
open scoped ComplexConjugate

namespace KnotHolonomy.ContractRevision20261110.SourcePositiveNormalRatio
open KnotHolonomy.Topology.ComplexLinearLocalWinding

theorem positive_linearCoefficient_ne_zero (J : ℂ →L[ℝ] ℂ)
    (hJ : 0<(realMatrix J).det) : linearCoefficient J≠0 := by
  have h := (determinant_pos_iff J).mp hJ
  exact norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) h)

theorem positive_normal_ratio_norm_lt_one
    (J : ℂ →L[ℝ] ℂ) (hJ : 0<(realMatrix J).det) (z w : ℂ) (hw : w≠0)
    (he : ‖z-J w‖≤(linearGap J/2)*‖w‖) :
    ‖z/(linearCoefficient J*w)-1‖<1 := by
  let a := linearCoefficient J
  let b := conjugateCoefficient J
  have hba : ‖b‖<‖a‖ := (determinant_pos_iff J).mp hJ
  have ha : a≠0 := positive_linearCoefficient_ne_zero J hJ
  have hwpos : 0<‖w‖ := norm_pos_iff.mpr hw
  have hg : linearGap J=‖a‖-‖b‖ := by
    exact abs_of_pos (sub_pos.mpr hba)
  have hzbound : ‖z-a*w‖≤((‖a‖-‖b‖)/2+‖b‖)*‖w‖ := by
    calc
      ‖z-a*w‖ = ‖(z-J w)+b*conj w‖ := by rw [realLinear_decomposition]; congr 1; ring
      _ ≤ ‖z-J w‖+‖b*conj w‖ := norm_add_le _ _
      _ ≤ (linearGap J/2)*‖w‖+‖b‖*‖w‖ := by
        simp only [norm_mul,Complex.norm_conj]
        linarith [he]
      _ = ((‖a‖-‖b‖)/2+‖b‖)*‖w‖ := by rw [hg]; ring
  have hstrict : ‖z-a*w‖<‖a‖*‖w‖ := by
    have hc : (‖a‖-‖b‖)/2+‖b‖<‖a‖ := by linarith
    exact hzbound.trans_lt (mul_lt_mul_of_pos_right hc hwpos)
  have hread : z/(a*w)-1=(z-a*w)/(a*w) := by
    rw [sub_div,div_self (mul_ne_zero ha hw)]
  change ‖z/(a*w)-1‖<1
  rw [hread,norm_div,norm_mul]
  exact (div_lt_one (mul_pos (norm_pos_iff.mpr ha) hwpos)).mpr hstrict

theorem positive_normal_ratio_re_pos
    (J : ℂ →L[ℝ] ℂ) (hJ : 0<(realMatrix J).det) (z w : ℂ) (hw : w≠0)
    (he : ‖z-J w‖≤(linearGap J/2)*‖w‖) :
    0<(z/(linearCoefficient J*w)).re := by
  have hn := positive_normal_ratio_norm_lt_one J hJ z w hw he
  have hr := (Complex.abs_re_le_norm (z/(linearCoefficient J*w)-1)).trans_lt hn
  have hl := (abs_lt.mp hr).1
  simp only [Complex.sub_re,Complex.one_re] at hl
  linarith

end KnotHolonomy.ContractRevision20261110.SourcePositiveNormalRatio
