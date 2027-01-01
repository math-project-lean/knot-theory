import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
One common subsequence identifies a fibrewise continuous operation across
two actual restricted measures. Only the geometric quasi-measure-preserving
map is used. Neither pointwise convergence of the original sequence nor
base-point continuity/measurability of the fibrewise operation is assumed.
-/
noncomputable section
set_option autoImplicit false
open Set Function Filter MeasureTheory
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261109.SourceCrossMeasureLimit

variable {M N E F : Type*} [MeasurableSpace M] [MeasurableSpace N]
  [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem continuous_pullback_of_L2_limits
    (mu : Measure M) (nu : Measure N) (f : M → N) (U : Set M) (Q : Set N)
    (hf : Measure.QuasiMeasurePreserving f (mu.restrict U) (nu.restrict Q))
    (P : M → E → F) (hP : ∀ x, Continuous (P x))
    (a : ℕ → N → E) (b : ℕ → M → F) (aLim : N → E) (bLim : M → F)
    (ha : Tendsto (fun i => eLpNorm (a i-aLim) 2 nu) atTop (𝓝 0))
    (hb : Tendsto (fun i => eLpNorm (b i-bLim) 2 mu) atTop (𝓝 0))
    (heq : ∀ i, ∀ᵐ x ∂mu.restrict U, b i x = P x (a i (f x))) :
    ∀ᵐ x ∂mu.restrict U, bLim x = P x (aLim (f x)) := by
  have haM := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) ha
  have hbM := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hb
  obtain ⟨na,hna,hap⟩ := haM.exists_seq_tendsto_ae
  obtain ⟨nb,hnb,hbp⟩ := (hbM.comp hna.tendsto_atTop).exists_seq_tendsto_ae
  have hin := hf.ae (ae_restrict_of_ae hap)
  have hout : ∀ᵐ x ∂mu.restrict U,
      Tendsto (fun i => b (na (nb i)) x) atTop (𝓝 (bLim x)) :=
    ae_restrict_of_ae hbp
  have hall : ∀ᵐ x ∂mu.restrict U, ∀ i, b i x = P x (a i (f x)) :=
    ae_all_iff.mpr heq
  filter_upwards [hin,hout,hall] with x hix hox hex
  have hp := ((hP x).tendsto (aLim (f x))).comp (hix.comp hnb.tendsto_atTop)
  have he : (fun i => b (na (nb i)) x) = fun i => P x (a (na (nb i)) (f x)) :=
    funext (fun i => hex (na (nb i)))
  rw [he] at hox
  exact tendsto_nhds_unique hox hp

theorem zero_outside_of_L2_limit
    (mu : Measure M) (U : Set M) (b : ℕ → M → F) (bLim : M → F)
    (hb : Tendsto (fun i => eLpNorm (b i-bLim) 2 mu) atTop (𝓝 0))
    (hz : ∀ i, ∀ᵐ x ∂mu, x∉U → b i x=0) :
    ∀ᵐ x ∂mu, x∉U → bLim x=0 := by
  have hbM := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hb
  obtain ⟨a,ha,hap⟩ := hbM.exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂mu, ∀ i, x∉U → b i x=0 := ae_all_iff.mpr hz
  filter_upwards [hap,hall] with x hx hzx
  intro hnot
  have he : (fun i => b (a i) x) = fun _ => 0 :=
    funext (fun i => hzx (a i) hnot)
  rw [he] at hx
  exact tendsto_nhds_unique hx tendsto_const_nhds

end KnotHolonomy.ContractRevision20261109.SourceCrossMeasureLimit
