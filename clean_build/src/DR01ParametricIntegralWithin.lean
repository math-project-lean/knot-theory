import DR01ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact

/-!
# Parameter integration on domains with boundary

This file proves differentiation of the actual interval integral within a
convex spatial domain.  Its assumptions concern the integrand and its spatial
derivative, not differentiation of the integral.  The proof uses compactness
of the time interval and the mean value estimate on the original domain.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01.Analytic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Joint continuity on a compact parameter interval gives uniform closeness
in that parameter, also for spatial points on the boundary of `s`. -/
theorem eventually_uniform_slice_norm_sub {s : Set E}
    (h : E → ℝ → F) (hh : ContinuousOn (Function.uncurry h) (s ×ˢ Icc (0 : ℝ) 1))
    {x : E} (hx : x ∈ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[s] x, ∀ t ∈ Icc (0 : ℝ) 1, ‖h y t - h x t‖ < ε := by
  let xs : s := ⟨x, hx⟩
  have hc : Continuous (fun z : s × Icc (0 : ℝ) 1 => h z.1 z.2) :=
    hh.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨z.1.property, z.2.property⟩)
  have hc0 : Continuous (fun z : s × Icc (0 : ℝ) 1 => h x z.2) :=
    hc.comp ((continuous_const (y := xs)).prodMk continuous_snd)
  have hnorm := (hc.sub hc0).norm
  have hbound : ∀ᶠ y : s in 𝓝 xs,
      ∀ t ∈ (univ : Set (Icc (0 : ℝ) 1)), ‖h y t - h x t‖ < ε := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    have hz : ‖h (xs : E) t - h x t‖ < ε := by simpa [xs] using hε
    have hev := (hnorm.continuousAt (x := (xs, t))).eventually (Iio_mem_nhds hz)
    simpa only [Pi.sub_apply] using hev
  apply (eventually_nhds_subtype_iff s xs
    (fun y => ∀ t ∈ Icc (0 : ℝ) 1, ‖h y t - h x t‖ < ε)).mp
  filter_upwards [hbound] with y hy
  intro t ht
  exact hy ⟨t, ht⟩ (mem_univ _)

/-- Differentiation under the interval integral within a convex domain.
The derivative identity is proved by integrating a uniform first-order
remainder estimate; it is not an input to this theorem. -/
theorem hasFDerivWithinAt_timeIntegral {s : Set E} (hs : Convex ℝ s)
    (h : E → ℝ → F) (h' : E → ℝ → E →L[ℝ] F)
    (hc : ContinuousOn (Function.uncurry h) (s ×ˢ Icc (0 : ℝ) 1))
    (hc' : ContinuousOn (Function.uncurry h') (s ×ˢ Icc (0 : ℝ) 1))
    (hd : ∀ x ∈ s, ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivWithinAt (fun y => h y t) (h' x t) s x)
    {x : E} (hx : x ∈ s) :
    HasFDerivWithinAt (timeIntegral h) (timeIntegral h' x) s x := by
  have hi (y : E) (hy : y ∈ s) : IntervalIntegrable (h y) volume 0 1 :=
    (hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hy, ht⟩)).intervalIntegrable_of_Icc (by norm_num)
  have hi' : IntervalIntegrable (h' x) volume 0 1 :=
    (hc'.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hx, ht⟩)).intervalIntegrable_of_Icc (by norm_num)
  have hia (v : E) : IntervalIntegrable (fun t => h' x t v) volume 0 1 :=
    ((hc'.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hx, ht⟩)).clm_apply continuousOn_const).intervalIntegrable_of_Icc
        (by norm_num)
  have hrem (y : E) (hy : y ∈ s) :
      timeIntegral h y - timeIntegral h x - timeIntegral h' x (y - x) =
      ∫ t in (0 : ℝ)..1, h y t - h x t - h' x t (y - x) := by
    simp only [timeIntegral]
    rw [ContinuousLinearMap.intervalIntegral_apply hi',
      intervalIntegral.integral_sub ((hi y hy).sub (hi x hx)) (hia (y - x)),
      intervalIntegral.integral_sub (hi y hy) (hi x hx)]
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := Metric.mem_nhdsWithin_iff.mp
    (eventually_uniform_slice_norm_sub h' hc' hx hε)
  apply Metric.mem_nhdsWithin_iff.mpr
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  have hmean (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖h y t - h x t - h' x t (y - x)‖ ≤ ε * ‖y - x‖ := by
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z hz => (hd z hz.2 t ht).mono inter_subset_right)
      (fun z hz => (hbound hz t ht).le)
      ((convex_ball x δ).inter hs) ⟨mem_ball_self hδ, hx⟩ hy
  change ‖timeIntegral h y - timeIntegral h x - timeIntegral h' x (y - x)‖ ≤
    ε * ‖y - x‖
  rw [hrem y hy.2]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1)
    (f := fun t => h y t - h x t - h' x t (y - x))
    (C := ε * ‖y - x‖) (fun t ht => hmean t (by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using uIoc_subset_uIcc ht))
  simpa using hnorm

#print axioms eventually_uniform_slice_norm_sub
#print axioms hasFDerivWithinAt_timeIntegral

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01.Analytic
