import KnotHolonomy.ContractRevision20261020.NativeFiniteJetNorm
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Completion consumers for an actual uniformly bounded linear core
operation. The limit retains the same whole-jet bound. Two actual L2
limits share a subsequence, so a fixed continuous coefficient operation
identifies that same limit with its literal physical output. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter MeasureTheory
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeLinearSequenceLimit

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

theorem nativeLinearSequence_cauchy
    (a : ℕ → X) (b : ℕ → Y) (x : X) (ha : Tendsto a atTop (𝓝 x))
    (C : ℝ≥0∞) (hC : C < ⊤)
    (hbound : ∀ n m, ‖b n-b m‖ₑ ≤ C*‖a n-a m‖ₑ) : CauchySeq b := by
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hdiff : Tendsto (fun n : ℕ × ℕ => ‖a n.1-a n.2‖ₑ) atTop (𝓝 0) := by
    simpa only [Function.comp_def,sub_self,enorm_zero] using
      ((ha.comp hfst).sub (ha.comp hsnd)).enorm
  have hupper : Tendsto (fun n : ℕ × ℕ => C*‖a n.1-a n.2‖ₑ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hdiff (Or.inr hC.ne)
  have hzero : Tendsto (fun n : ℕ × ℕ => ‖b n.1-b n.2‖ₑ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Tendsto (fun _ : ℕ × ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
      hupper (fun _ => bot_le) (fun n => hbound n.1 n.2)
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  simpa only [Function.comp_def,toReal_enorm,ENNReal.toReal_zero,dist_eq_norm] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hzero

theorem nativeLinearSequence_limit_norm
    (a : ℕ → X) (b : ℕ → Y) (x : X) (y : Y)
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y))
    (C : ℝ≥0∞) (hC : C < ⊤) (hbound : ∀ n, ‖b n‖ₑ ≤ C*‖a n‖ₑ) :
    ‖y‖ₑ ≤ C*‖x‖ₑ := by
  have hr : Tendsto (fun n => C*‖a n‖ₑ) atTop (𝓝 (C*‖x‖ₑ)) :=
    ENNReal.Tendsto.const_mul ha.enorm (Or.inr hC.ne)
  exact le_of_tendsto_of_tendsto hb.enorm hr (Eventually.of_forall hbound)

variable {A : Type*} [MeasurableSpace A]

theorem nativeContinuous_of_L2_limits (mu : Measure A)
    (f : X → Y) (hf : Continuous f)
    (a : ℕ → A → X) (b : ℕ → A → Y) (aLim : A → X) (bLim : A → Y)
    (ha : Tendsto (fun n => eLpNorm (a n-aLim) 2 mu) atTop (𝓝 0))
    (hb : Tendsto (fun n => eLpNorm (b n-bLim) 2 mu) atTop (𝓝 0))
    (heq : ∀ n, ∀ᵐ q ∂mu, b n q = f (a n q)) :
    ∀ᵐ q ∂mu, bLim q = f (aLim q) := by
  have haM := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) ha
  have hbM := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hb
  obtain ⟨na,hna,hap⟩ := haM.exists_seq_tendsto_ae
  obtain ⟨nb,hnb,hbp⟩ := (hbM.comp hna.tendsto_atTop).exists_seq_tendsto_ae
  have heqAll : ∀ᵐ q ∂mu, ∀ n, b n q = f (a n q) := ae_all_iff.mpr heq
  filter_upwards [hap,hbp,heqAll] with q haq hbq hq
  have haf : Tendsto (fun n => f (a (na (nb n)) q)) atTop (𝓝 (f (aLim q))) :=
    (hf.tendsto (aLim q)).comp (haq.comp hnb.tendsto_atTop)
  have hs : (fun n => b (na (nb n)) q) = fun n => f (a (na (nb n)) q) :=
    funext (fun n => hq (na (nb n)))
  simp only [Function.comp_def] at hbq
  rw [hs] at hbq
  exact tendsto_nhds_unique hbq haf

end KnotHolonomy.ContractRevision20261020.NativeLinearSequenceLimit
