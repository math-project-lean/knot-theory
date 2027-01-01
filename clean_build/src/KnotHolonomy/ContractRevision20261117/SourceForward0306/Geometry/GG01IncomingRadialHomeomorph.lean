import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingNativeSeam
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

def nativeRadialScale (r : ℝ) (v : E2) : E2 := (‖v‖^r) • radialUnit v

theorem nativeRadialScale_zero (r : ℝ) : nativeRadialScale r 0 = 0 := by
  simp [nativeRadialScale,radialUnit]

theorem nativeRadialScale_norm (r : ℝ) (hr : 0<r) (v : E2) :
    ‖nativeRadialScale r v‖=‖v‖^r := by
  by_cases hv : v=0
  · subst v
    simp [nativeRadialScale_zero,Real.zero_rpow hr.ne']
  · rw [nativeRadialScale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      radialUnit_norm hv,mul_one]

theorem nativeRadialScale_continuous (r : ℝ) (hr : 0<r) : Continuous (nativeRadialScale r) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  have hc : Continuous (fun w : E2 => ‖w‖ ^ r) := continuous_norm.rpow_const (by intro w; exact Or.inr hr.le)
  by_cases hv : v=0
  · subst v
    change Tendsto (nativeRadialScale r) (𝓝 0) (𝓝 (nativeRadialScale r 0))
    rw [nativeRadialScale_zero, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [ContinuousAt,Function.comp_def,nativeRadialScale_norm r hr,norm_zero,Real.zero_rpow hr.ne'] using hc.continuousAt (x := (0 : E2))
  · have hi : ContinuousAt (fun w : E2 => ‖w‖⁻¹) v := continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hv)
    exact hc.continuousAt.smul (hi.smul continuousAt_id)

theorem nativeRadialScale_unit (r : ℝ) (v : E2) (hv : v≠0) :
    radialUnit (nativeRadialScale r v)=radialUnit v := by
  have h : 0<‖v‖^r := Real.rpow_pos_of_pos (norm_pos_iff.mpr hv) r
  unfold nativeRadialScale
  change ‖(‖v‖^r) • radialUnit v‖⁻¹ • ((‖v‖^r) • radialUnit v) = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos h,radialUnit_norm hv,mul_one,smul_smul,inv_mul_cancel₀ h.ne',one_smul]

theorem nativeRadialScale_comp (r s : ℝ) (hs : 0<s) (v : E2) :
    nativeRadialScale r (nativeRadialScale s v)=nativeRadialScale (s*r) v := by
  by_cases hv : v=0
  · subst v
    simp only [nativeRadialScale_zero]
  · unfold nativeRadialScale at ⊢
    change (‖nativeRadialScale s v‖^r) • radialUnit (nativeRadialScale s v) = _
    rw [nativeRadialScale_unit s v hv,nativeRadialScale_norm s hs,←Real.rpow_mul (norm_nonneg v)]

theorem nativeRadialScale_one (v : E2) : nativeRadialScale 1 v=v := by
  by_cases h : v=0
  · subst v; exact nativeRadialScale_zero 1
  · rw [nativeRadialScale,Real.rpow_one,radialUnit,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]

def incomingRadialHomeomorph (r : ℝ) (hr : 0<r) : E2 ≃ₜ E2 where
  toFun := nativeRadialScale r
  invFun := nativeRadialScale r⁻¹
  left_inv v := by rw [nativeRadialScale_comp r⁻¹ r hr,mul_inv_cancel₀ hr.ne',nativeRadialScale_one]
  right_inv v := by rw [nativeRadialScale_comp r r⁻¹ (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne',nativeRadialScale_one]
  continuous_toFun := nativeRadialScale_continuous r hr
  continuous_invFun := nativeRadialScale_continuous r⁻¹ (inv_pos.mpr hr)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingRadialHomeomorph
