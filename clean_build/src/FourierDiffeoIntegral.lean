import GeometryDensity
import Mathlib.MeasureTheory.Function.Jacobian
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 400000
open Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P038.DiffeoIntegral
variable {d : ℕ} {U K : Set (NativeE d)}
  (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
  (g : NativeE d → NativeE d) (hg : ContDiffOn ℝ ∞ g U)
  (hginj : Set.InjOn g K)
  (hdet : ∀ x ∈ U, (fderiv ℝ g x).det ≠ 0)

include hU hK hKU hg hginj hdet in
/-- Compact change of variables gives one bound for every nonnegative
integrable energy, including the finite original weak-jet energy. -/
theorem compact_pullback_bound : ∃ J : ℝ, 0 < J ∧
    ∀ E : NativeE d → ℝ, Continuous E → (∀ x, 0 ≤ E x) → Integrable E volume →
      (∫ x in K, E (g x)) ≤ J * ∫ x, E x := by
  have hc : ContinuousOn (fun x => |(fderiv ℝ g x).det|) U :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hg.continuousOn_fderiv_of_isOpen hU (by simp))).abs
  obtain ⟨a,ha,halower⟩ := P038Geometry.positive_compact_lower_bound hK hKU hc
    (fun x hx => abs_pos.2 (hdet x hx))
  refine ⟨a⁻¹,inv_pos.2 ha,?_⟩
  intro E hEc hEpos hEi
  have hcomp : ContinuousOn (fun x => E (g x)) K :=
    hEc.comp_continuousOn (hg.continuousOn.mono hKU)
  have hcompI : IntegrableOn (fun x => E (g x)) K volume := hcomp.integrableOn_compact hK
  have hmulI : IntegrableOn (fun x => |(fderiv ℝ g x).det| * E (g x)) K volume :=
    ((hc.mono hKU).mul hcomp).integrableOn_compact hK
  have hmono := setIntegral_mono_on (hcompI.const_mul a) hmulI hK.measurableSet
    (fun x hx => mul_le_mul_of_nonneg_right (halower x hx) (hEpos (g x)))
  rw [integral_const_mul] at hmono
  have hjac := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (NativeE d))
    hK.measurableSet
    (fun x hx => (((hg x (hKU hx)).contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) hginj E
  simp only [smul_eq_mul] at hjac
  have htotal : a * (∫ x in K, E (g x)) ≤ ∫ x, E x :=
    hmono.trans (hjac.symm.le.trans
      (setIntegral_le_integral hEi (Filter.Eventually.of_forall hEpos)))
  calc
    _ = a⁻¹ * (a * ∫ x in K, E (g x)) := by rw [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left htotal (inv_nonneg.2 ha.le)
end P038.DiffeoIntegral
