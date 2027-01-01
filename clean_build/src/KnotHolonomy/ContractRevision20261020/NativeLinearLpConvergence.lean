import KnotHolonomy.ContractRevision20261020.NativeLocalL2Limits
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! The actual continuous linear coordinate projections preserve the
same Lp limit. This is used for the genuine tensor and fiber coordinates
of the single canonical normal-cover jet family. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

variable {α E F ι : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem nativeContinuousLinearMap_Lp_tendsto
    (μ : Measure α) (p : ℝ≥0∞) (L : E →L[ℝ] F) (l : Filter ι)
    (f : ι → α → E) (g : α → E)
    (hf : ∀ N, AEStronglyMeasurable (f N) μ) (hg : AEStronglyMeasurable g μ)
    (hconv : Tendsto (fun N => eLpNorm (f N-g) p μ) l (𝓝 0)) :
    Tendsto (fun N => eLpNorm ((fun x => L (f N x))-(fun x => L (g x))) p μ) l (𝓝 0) := by
  have hupper := ENNReal.Tendsto.const_mul hconv
    (Or.inr (show ‖‖L‖‖ₑ ≠ ⊤ from enorm_lt_top.ne))
  simp only [mul_zero] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ => bot_le)
  intro N
  have hm := (L.continuous.comp_aestronglyMeasurable (hf N)).sub
    (L.continuous.comp_aestronglyMeasurable hg)
  calc
    _ ≤ eLpNorm (‖L‖ • (fun x => ‖f N x-g x‖)) p μ := by
      apply eLpNorm_mono_ae_real hm
      exact Eventually.of_forall fun x => by
        simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub] using L.le_opNorm (f N x-g x)
    _ = ‖‖L‖‖ₑ * eLpNorm (f N-g) p μ := by
      rw [eLpNorm_const_smul]
      have hnorm : eLpNorm (fun x => ‖f N x-g x‖) p μ = eLpNorm (f N-g) p μ := by
        simpa only [Pi.sub_apply] using eLpNorm_norm (f N-g) ((hf N).sub hg) (p := p)
      rw [hnorm]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
