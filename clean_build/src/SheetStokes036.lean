import SurfaceSplit036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff

namespace Knot036.Chart

private theorem sheet_supported_mul {U : Set Axis2} {a f : Axis2 → ℝ}
    (hu : IsOpen U) (ha : Continuous a) (hk : HasCompactSupport a)
    (hK : tsupport a ⊆ U) (hf : ContinuousOn f U) :
    Integrable (fun x => a x * f x) volume := by
  have hCont : Continuous (fun x => a x * f x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ tsupport a
    · exact ha.continuousAt.mul (hf.continuousAt (hu.mem_nhds (hK hx)))
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change a y * f y = 0
      rw [show a y = 0 from hy, zero_mul]
  refine hCont.integrable_of_hasCompactSupport (hk.mono' ?_)
  intro x hx
  by_contra hn
  exact hx (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hn, zero_mul])

theorem sheet_parts {U : Set Axis2} {b f : Axis2 → ℝ} (hu : IsOpen U)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (hK : tsupport b ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (v : Axis2) :
    Integrable (fun x => b x * fderiv ℝ f x v) volume ∧
      Integrable (fun x => fderiv ℝ b x v * f x) volume ∧
      (∫ x, b x * fderiv ℝ f x v) = - ∫ x, fderiv ℝ b x v * f x := by
  have hFDeriv : ContinuousOn (fderiv ℝ f) U := by
    intro x hx
    have h : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
      (hf.contDiffAt (hu.mem_nhds hx)).fderiv_right (by simp)
    exact h.continuousAt.continuousWithinAt
  let db (x : Axis2) := fderiv ℝ b x v
  have hDbSmooth : ContDiff ℝ ∞ db :=
    (hb.fderiv_right (by simp)).clm_apply contDiff_const
  have hDbSupp : tsupport db ⊆ tsupport b := tsupport_fderiv_apply_subset ℝ v
  have hDbCompact : HasCompactSupport db := hk.of_isClosed_subset (isClosed_tsupport db) hDbSupp
  have hLeft : Integrable (fun x => b x * fderiv ℝ f x v) volume :=
    sheet_supported_mul hu hb.continuous hk hK (hFDeriv.clm_apply continuousOn_const)
  have hRight : Integrable (fun x => fderiv ℝ b x v * f x) volume :=
    sheet_supported_mul hu hDbSmooth.continuous hDbCompact (hDbSupp.trans hK) hf.continuousOn
  have hProd : Integrable (fun x => b x * f x) volume :=
    sheet_supported_mul hu hb.continuous hk hK hf.continuousOn
  refine ⟨hLeft, hRight, ?_⟩
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    hRight hLeft hProd (fun x _ => hb.differentiable (by simp) x)
    (fun x hx => (hf.contDiffAt (hu.mem_nhds (hK hx))).differentiableAt (by simp))

theorem sheet_stokes {U : Set Axis2} {b f g : Axis2 → ℝ} (hu : IsOpen U)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (hK : tsupport b ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (v w : Axis2) :
    (∫ x, b x * (fderiv ℝ g x v - fderiv ℝ f x w)) =
      ∫ x, (fderiv ℝ b x w * f x - fderiv ℝ b x v * g x) := by
  obtain ⟨hG, hbG, hPartsG⟩ := sheet_parts hu hb hk hK hg v
  obtain ⟨hF, hbF, hPartsF⟩ := sheet_parts hu hb hk hK hf w
  calc
    (∫ x, b x * (fderiv ℝ g x v - fderiv ℝ f x w)) =
        (∫ x, b x * fderiv ℝ g x v) - ∫ x, b x * fderiv ℝ f x w := by
      simp_rw [mul_sub]
      exact integral_sub hG hF
    _ = (∫ x, fderiv ℝ b x w * f x) - ∫ x, fderiv ℝ b x v * g x := by
      rw [hPartsG, hPartsF]
      abel
    _ = _ := (integral_sub hbF hbG).symm

#print axioms sheet_parts
#print axioms sheet_stokes

end Knot036.Chart
