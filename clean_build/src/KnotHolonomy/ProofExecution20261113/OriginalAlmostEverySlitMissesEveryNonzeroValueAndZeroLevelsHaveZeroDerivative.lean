import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff ENNReal NNReal BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13700000
set_option synthInstance.maxHeartbeats 510000
set_option maxRecDepth 10000
open scoped Pointwise
set_option maxHeartbeats 20500000

namespace KnotHolonomy.ProofExecution20261113.OriginalAlmostEverySlitMissesEveryNonzeroValueAndZeroLevelsHaveZeroDerivative

private theorem phase_for_measurable (g : (Fin 3 → ℝ) → ℂ) (hg : Measurable g) :
    ∃ κ : ℂ, ‖κ‖ = 1 ∧ ∀ᵐ x ∂volume, g x ≠ 0 → κ * g x ∈ Complex.slitPlane := by
  let B := fun t : ℝ => {x | g x ≠ 0 ∧ (g x).im + t * (g x).re = 0}
  have hm (t : ℝ) : MeasurableSet (B t) := by
    have hc : Measurable (fun x => (g x).im + t * (g x).re) :=
      (Complex.continuous_im.measurable.comp hg).add
        (measurable_const.mul (Complex.continuous_re.measurable.comp hg))
    exact (hg (measurableSet_singleton (0 : ℂ))).compl.inter
      (hc (measurableSet_singleton (0 : ℝ)))
  have hd : Pairwise (fun t s => Disjoint (B t) (B s)) := by
    intro t s hts
    apply Set.disjoint_left.mpr
    intro x ht hs
    have he : (t - s) * (g x).re = 0 := by
      rw [sub_mul]
      exact sub_eq_zero.mpr (add_left_cancel (ht.2.trans hs.2.symm))
    have hr := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hts)
    have hi := ht.2
    rw [hr, mul_zero, add_zero] at hi
    exact ht.1 (Complex.ext hr hi)
  have hcount := Measure.countable_meas_pos_of_disjoint_iUnion (μ := volume) hm hd
  obtain ⟨t,ht⟩ : ∃ t : ℝ, ¬ 0 < volume (B t) := by
    by_contra! hall
    have hc : (Ioo (0 : ℝ) 1).Countable := hcount.mono (fun t _ => hall t)
    have hv := hc.measure_zero volume
    simp [Real.volume_Ioo] at hv
  have hzero : volume (B t) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
  let w : ℂ := 1 + (t : ℂ) * Complex.I
  have hw : w ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp [w] at h
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hn]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with x hx
  intro hgx
  apply Complex.mem_slitPlane_iff.mpr
  right
  have him : (w * g x).im ≠ 0 := by
    simpa [w, Complex.mul_im, Complex.mul_re] using
      (show (g x).im + t * (g x).re ≠ 0 from fun he => hx ⟨hgx,he⟩)
  rw [smul_mul_assoc, Complex.smul_im, smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero hn) him

private theorem directional_zero (S : Set (Fin 3 → ℝ)) (hS : MeasurableSet S)
    (v : Fin 3 → ℝ) :
    ∀ᵐ x ∂volume, x ∈ S → ¬ ∀ᶠ t in 𝓝[≠] (0 : ℝ), x + t • v ∉ S := by
  let t := fun k : ℕ => 1 / ((k : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall ?_⟩
    intro k
    change t k ≠ 0
    unfold t
    positivity
  have hv : Tendsto (fun k => t k • v) atTop (𝓝 0) := by
    simpa only [zero_smul] using ht.smul_const v
  let B := fun n : ℕ => S ∩ ⋂ k ≥ n, (fun x => x + t k • v) ⁻¹' Sᶜ
  have hm (n : ℕ) : MeasurableSet (B n) :=
    hS.inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      hS.compl.preimage (measurable_id.add measurable_const))
  have hz (n : ℕ) : volume (B n) = 0 := by
    by_contra hn
    have hnear := Measure.sub_mem_nhds_zero_of_addHaar_pos volume (B n) (hm n) (pos_of_ne_zero hn)
    have hret : ∀ᶠ k in atTop, t k • v ∈ B n - B n := hv hnear
    obtain ⟨k,hk,hd⟩ := ((eventually_ge_atTop n).and hret).exists
    obtain ⟨y,hy,x,hx,he⟩ := Set.mem_sub.mp hd
    have hnot : x + t k • v ∉ S := mem_iInter₂.mp hx.2 k hk
    apply hnot
    rw [← he, add_comm, sub_add_cancel]
    exact hy.1
  have hall : ∀ᵐ x ∂volume, ∀ n, x ∉ B n :=
    ae_all_iff.mpr fun n => measure_eq_zero_iff_ae_notMem.mp (hz n)
  filter_upwards [hall] with x hx
  intro hxs havoid
  obtain ⟨n,hn⟩ := eventually_atTop.1 (ht'.eventually havoid)
  exact hx n ⟨hxs, mem_iInter₂.mpr (fun k hk => hn k hk)⟩



theorem a_unit_rotation_avoids_the_slit_almost_everywhere_off_zero_and_all_smooth_zero_levels_have_zero_differential_almost_everywhere :
  let E := Fin 3 → ℝ
    ∀ (U : Set E), IsOpen U →
    (∀ f : E → ℂ, ContinuousOn f U →
      ∃ κ : ℂ, ‖κ‖ = 1 ∧
        ∀ᵐ x ∂volume.restrict U, f x ≠ 0 → κ * f x ∈ Complex.slitPlane) ∧
    (∀ f : E → ℂ, ContDiffOn ℝ ∞ f U →
      ∀ᵐ x ∂volume.restrict U, f x = 0 → fderiv ℝ f x = 0) := by
  classical
  intro E U hU
  constructor
  · intro f hf
    let g := U.piecewise f (fun _ => 0)
    have hg : Measurable g :=
      hf.measurable_piecewise continuous_const.continuousOn hU.measurableSet
    obtain ⟨κ,hκ,hgood⟩ := phase_for_measurable g hg
    refine ⟨κ,hκ,(ae_restrict_iff' hU.measurableSet).mpr ?_⟩
    filter_upwards [hgood] with x hx
    intro hu
    change g x ≠ 0 → κ * g x ∈ Complex.slitPlane at hx
    simpa [g, hu] using hx
  · intro f hf
    let g := U.piecewise f (fun _ => 0)
    have hg : Measurable g :=
      hf.continuousOn.measurable_piecewise continuous_const.continuousOn hU.measurableSet
    let S := U ∩ g ⁻¹' {0}
    have hS : MeasurableSet S := hU.measurableSet.inter (hg (measurableSet_singleton _))
    let e : Fin 3 → E := fun j => Pi.single j 1
    have hall : ∀ᵐ x ∂volume, ∀ j : Fin 3, x ∈ S →
        ¬ ∀ᶠ t in 𝓝[≠] (0 : ℝ), x + t • e j ∉ S :=
      ae_all_iff.mpr (fun j => directional_zero S hS (e j))
    apply (ae_restrict_iff' hU.measurableSet).mpr
    filter_upwards [hall] with x hx
    intro hxu hz
    have hxs : x ∈ S := ⟨hxu, show g x = 0 by simp [g, hxu, hz]⟩
    have hfd : DifferentiableAt ℝ f x :=
      (hf.differentiableOn (by simp) x hxu).differentiableAt (hU.mem_nhds hxu)
    have he (j : Fin 3) : fderiv ℝ f x (e j) = 0 := by
      by_contra hn
      have hline : HasDerivAt (fun t : ℝ => x + t • e j) (e j) 0 := by
        have h := ((hasDerivAt_id' (0 : ℝ)).smul_const (e j)).const_add x
        rw [one_smul] at h
        exact h
      have hcomp := hfd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
      apply hx j hxs
      filter_upwards [hcomp.eventually_ne (c := (0 : ℂ)) hn] with t ht
      intro hy
      apply ht
      change f (x + t • e j) = 0
      have hgy : g (x + t • e j) = 0 := hy.2
      simpa [g, hy.1] using hgy
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ f x v = 0
    have hv : v = ∑ i, v i • e i := by
      funext j
      rw [Finset.sum_apply]
      change v j = ∑ i : Fin 3, v i * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j
      simp [Pi.single_apply]
    rw [hv, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, he, smul_zero]

end KnotHolonomy.ProofExecution20261113.OriginalAlmostEverySlitMissesEveryNonzeroValueAndZeroLevelsHaveZeroDerivative
