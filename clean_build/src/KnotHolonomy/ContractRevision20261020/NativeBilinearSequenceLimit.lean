import KnotHolonomy.ContractRevision20261020.NativeFiniteJetNorm
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! A quantitative bilinear difference estimate makes the SAME output
sequence Cauchy when both unchanged input sequences converge. This is the
completion consumer for the actual original core bracket estimate. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeBilinearSequenceLimit

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]

theorem nativeBilinearSequence_cauchy
    (a : ℕ → X) (b : ℕ → Y) (c : ℕ → Z) (x : X) (y : Y)
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y))
    (C : ℝ≥0∞) (hC : C < ⊤)
    (hbound : ∀ n m, ‖c n-c m‖ₑ ≤
      C*‖a n-a m‖ₑ*‖b n‖ₑ+C*‖a m‖ₑ*‖b n-b m‖ₑ) : CauchySeq c := by
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have ha1 : Tendsto (fun n : ℕ × ℕ => a n.1) atTop (𝓝 x) := ha.comp hfst
  have ha2 : Tendsto (fun n : ℕ × ℕ => a n.2) atTop (𝓝 x) := ha.comp hsnd
  have hb1 : Tendsto (fun n : ℕ × ℕ => b n.1) atTop (𝓝 y) := hb.comp hfst
  have hb2 : Tendsto (fun n : ℕ × ℕ => b n.2) atTop (𝓝 y) := hb.comp hsnd
  have hda : Tendsto (fun n : ℕ × ℕ => ‖a n.1-a n.2‖ₑ) atTop (𝓝 0) := by
    simpa only [sub_self,enorm_zero] using (ha1.sub ha2).enorm
  have hdb : Tendsto (fun n : ℕ × ℕ => ‖b n.1-b n.2‖ₑ) atTop (𝓝 0) := by
    simpa only [sub_self,enorm_zero] using (hb1.sub hb2).enorm
  have hleft0 : Tendsto (fun n : ℕ × ℕ => C*‖a n.1-a n.2‖ₑ)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hda (Or.inr hC.ne)
  have hleft : Tendsto (fun n : ℕ × ℕ => C*‖a n.1-a n.2‖ₑ*‖b n.1‖ₑ)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul hleft0
      (Or.inr enorm_ne_top) hb1.enorm (Or.inr ENNReal.zero_ne_top)
  have hright0 : Tendsto (fun n : ℕ × ℕ => C*‖a n.2‖ₑ)
      atTop (𝓝 (C*‖x‖ₑ)) :=
    ENNReal.Tendsto.const_mul ha2.enorm (Or.inr hC.ne)
  have hright : Tendsto (fun n : ℕ × ℕ => C*‖a n.2‖ₑ*‖b n.1-b n.2‖ₑ)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.mul hright0
      (Or.inr ENNReal.zero_ne_top) hdb
      (Or.inr (ENNReal.mul_lt_top hC enorm_lt_top).ne)
  have hzero : Tendsto (fun n : ℕ × ℕ => ‖c n.1-c n.2‖ₑ) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ × ℕ =>
        C*‖a n.1-a n.2‖ₑ*‖b n.1‖ₑ+C*‖a n.2‖ₑ*‖b n.1-b n.2‖ₑ)
        atTop (𝓝 0) := by
      simpa only [add_zero] using hleft.add hright
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Tendsto (fun _ : ℕ × ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
      hupper (fun _ => bot_le) (fun n => hbound n.1 n.2)
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  simpa only [Function.comp_def,toReal_enorm,ENNReal.toReal_zero,dist_eq_norm] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hzero

theorem nativeBilinearSequence_limit_norm
    (a : ℕ → X) (b : ℕ → Y) (c : ℕ → Z) (x : X) (y : Y) (z : Z)
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y))
    (hc : Tendsto c atTop (𝓝 z)) (C : ℝ≥0∞) (hC : C < ⊤)
    (hbound : ∀ n, ‖c n‖ₑ ≤ C*‖a n‖ₑ*‖b n‖ₑ) :
    ‖z‖ₑ ≤ C*‖x‖ₑ*‖y‖ₑ := by
  have hCa : Tendsto (fun n => C*‖a n‖ₑ) atTop (𝓝 (C*‖x‖ₑ)) :=
    ENNReal.Tendsto.const_mul ha.enorm (Or.inr hC.ne)
  have hr : Tendsto (fun n => C*‖a n‖ₑ*‖b n‖ₑ) atTop (𝓝 (C*‖x‖ₑ*‖y‖ₑ)) :=
    ENNReal.Tendsto.mul hCa (Or.inr enorm_ne_top) hb.enorm
      (Or.inr (ENNReal.mul_lt_top hC enorm_lt_top).ne)
  exact le_of_tendsto_of_tendsto hc.enorm hr (Eventually.of_forall hbound)

end KnotHolonomy.ContractRevision20261020.NativeBilinearSequenceLimit
