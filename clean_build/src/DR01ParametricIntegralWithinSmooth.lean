import DR01ParametricIntegralWithin
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Smooth parameter integration within the original spatial domain

The integral regularity and exterior-derivative interchange are consequences
of `ContDiffOn` on the same product domain.  In particular no smooth extension
across a boundary, derivative/integral interchange, or primitive is assumed.
The convex spatial sets used here are local coordinate neighborhoods; their
identification with actual SC01/GC12 chart neighborhoods is a separate step.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Filter MeasureTheory Metric ContinuousAlternatingMap
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01.Analytic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
/-- Compact-parameter integration preserves continuity within any domain. -/
theorem continuousOn_timeIntegral {s : Set E} (h : E → ℝ → F)
    (hc : ContinuousOn (Function.uncurry h) (s ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (timeIntegral h) s := by
  have hi (y : E) (hy : y ∈ s) : IntervalIntegrable (h y) volume 0 1 :=
    (hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hy, ht⟩)).intervalIntegrable_of_Icc (by norm_num)
  intro x hx
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  filter_upwards [eventually_uniform_slice_norm_sub h hc hx (half_pos hε),
    self_mem_nhdsWithin] with y hy hys
  rw [dist_eq_norm]
  have heq : timeIntegral h y - timeIntegral h x =
      ∫ t in (0 : ℝ)..1, h y t - h x t := by
    simp only [timeIntegral]
    rw [intervalIntegral.integral_sub (hi y hys) (hi x hx)]
  rw [heq]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := fun t => h y t - h x t) (C := ε / 2)
    (fun t ht => (hy t (by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using uIoc_subset_uIcc ht)).le)
  exact (by simpa using hbound : ‖∫ t in (0 : ℝ)..1, h y t - h x t‖ ≤ ε / 2).trans_lt
    (half_lt_self hε)

/-- The spatial component of the product-domain derivative. -/
def spatialDerivativeWithin (s : Set E) (h : E → ℝ → F) (x : E) (t : ℝ) : E →L[ℝ] F :=
  (fderivWithin ℝ (Function.uncurry h) (s ×ˢ Icc (0 : ℝ) 1) (x, t)).comp
    (ContinuousLinearMap.inl ℝ E ℝ)

theorem hasFDerivWithinAt_spatialSlice {s : Set E} (h : E → ℝ → F)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) (s ×ˢ Icc (0 : ℝ) 1))
    {x : E} (hx : x ∈ s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasFDerivWithinAt (fun y => h y t) (spatialDerivativeWithin s h x t) s x := by
  have hpair : HasFDerivWithinAt (fun y : E => (y, t))
      (ContinuousLinearMap.inl ℝ E ℝ) s x :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t).hasFDerivWithinAt
  have hmap : MapsTo (fun y : E => (y, t)) s (s ×ˢ Icc (0 : ℝ) 1) :=
    fun _ hy => ⟨hy, ht⟩
  exact ((hh.differentiableOn (by norm_num) (x, t) ⟨hx, ht⟩).hasFDerivWithinAt).comp x
    hpair hmap

theorem contDiffOn_spatialDerivativeWithin {s : Set E} (hus : UniqueDiffOn ℝ s)
    (h : E → ℝ → F) {n m : ℕ∞ω}
    (hh : ContDiffOn ℝ n (Function.uncurry h) (s ×ˢ Icc (0 : ℝ) 1))
    (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (Function.uncurry (spatialDerivativeWithin s h))
      (s ×ˢ Icc (0 : ℝ) 1) := by
  exact (hh.fderivWithin (hus.prod uniqueDiffOn_Icc_zero_one) hmn).clm_comp contDiffOn_const

theorem hasFDerivWithinAt_timeIntegral_of_contDiffOn {s : Set E}
    (hs : Convex ℝ s) (hus : UniqueDiffOn ℝ s) (h : E → ℝ → F)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) (s ×ˢ Icc (0 : ℝ) 1))
    {x : E} (hx : x ∈ s) :
    HasFDerivWithinAt (timeIntegral h) (timeIntegral (spatialDerivativeWithin s h) x) s x := by
  exact hasFDerivWithinAt_timeIntegral hs h (spatialDerivativeWithin s h) hh.continuousOn
    (contDiffOn_spatialDerivativeWithin hus h hh (m := 0) (by norm_num)).continuousOn
    (fun _ hy _ ht => hasFDerivWithinAt_spatialSlice h hh hy ht) hx

theorem fderivWithin_timeIntegral {s : Set E}
    (hs : Convex ℝ s) (hus : UniqueDiffOn ℝ s) (h : E → ℝ → F)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) (s ×ˢ Icc (0 : ℝ) 1))
    {x : E} (hx : x ∈ s) :
    fderivWithin ℝ (timeIntegral h) s x = timeIntegral (spatialDerivativeWithin s h) x :=
  (hasFDerivWithinAt_timeIntegral_of_contDiffOn hs hus h hh hx).fderivWithin (hus x hx)

/-- Exterior differentiation within the same domain commutes with the genuine
time integral.  This uses the same `extDerivWithin` as SC01's native local `d`.
-/
theorem extDerivWithin_timeIntegral [CompleteSpace F] {s : Set E}
    (hs : Convex ℝ s) (hus : UniqueDiffOn ℝ s) {k : ℕ}
    (h : E → ℝ → E [⋀^Fin k]→L[ℝ] F)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) (s ×ˢ Icc (0 : ℝ) 1))
    {x : E} (hx : x ∈ s) :
    extDerivWithin (timeIntegral h) s x =
      timeIntegral (fun y t => extDerivWithin (fun z => h z t) s y) x := by
  have hc := (contDiffOn_spatialDerivativeWithin hus h hh (m := 0) (by norm_num)).continuousOn
  have hi : IntervalIntegrable (spatialDerivativeWithin s h x) volume 0 1 :=
    (hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hx, ht⟩)).intervalIntegrable_of_Icc (by norm_num)
  rw [extDerivWithin, fderivWithin_timeIntegral hs hus h hh hx]
  change (alternatizeUncurryFinCLM ℝ E F)
      (∫ t in (0 : ℝ)..1, spatialDerivativeWithin s h x t) =
    ∫ t in (0 : ℝ)..1, alternatizeUncurryFin (fderivWithin ℝ (fun z => h z t) s x)
  rw [← (alternatizeUncurryFinCLM ℝ E F).intervalIntegral_comp_comm hi]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
  change (alternatizeUncurryFinCLM ℝ E F) (spatialDerivativeWithin s h x t) =
    alternatizeUncurryFin (fderivWithin ℝ (fun z => h z t) s x)
  rw [alternatizeUncurryFinCLM_apply,
    (hasFDerivWithinAt_spatialSlice h hh hx ht').fderivWithin (hus x hx)]

section Smoothness

universe u
variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Finite-order smoothness is obtained by induction using the proved within
derivative identity.  Equal universes suffice for all SC01 coordinate spaces. -/
theorem contDiffOn_timeIntegral_nat (n : ℕ) {s : Set X}
    (hs : Convex ℝ s) (hus : UniqueDiffOn ℝ s) (h : X → ℝ → Y)
    (hh : ContDiffOn ℝ (n : ℕ∞ω) (Function.uncurry h) (s ×ˢ Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ (n : ℕ∞ω) (timeIntegral h) s := by
  induction n generalizing Y with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_timeIntegral h hh.continuousOn
  | succ n ih =>
    have hh1 : ContDiffOn ℝ 1 (Function.uncurry h) (s ×ˢ Icc (0 : ℝ) 1) :=
      hh.of_le (by exact_mod_cast Nat.succ_pos n)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hus]
    refine ⟨?_, by simp, ?_⟩
    · intro x hx
      exact (hasFDerivWithinAt_timeIntegral_of_contDiffOn hs hus h hh1 hx).differentiableWithinAt
    · have hhd : ContDiffOn ℝ (n : ℕ∞ω)
          (Function.uncurry (spatialDerivativeWithin s h)) (s ×ˢ Icc (0 : ℝ) 1) :=
        contDiffOn_spatialDerivativeWithin hus h hh (by simp)
      exact (ih (spatialDerivativeWithin s h) hhd).congr
        (fun x hx => fderivWithin_timeIntegral hs hus h hh1 hx)

/-- Smoothness up to every order, including the actual boundary of `s`. -/
theorem contDiffOn_timeIntegral_infty {s : Set X}
    (hs : Convex ℝ s) (hus : UniqueDiffOn ℝ s) (h : X → ℝ → Y)
    (hh : ContDiffOn ℝ ∞ (Function.uncurry h) (s ×ˢ Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ ∞ (timeIntegral h) s := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_timeIntegral_nat n hs hus h (hh.of_le (by simp))

end Smoothness

#print axioms continuousOn_timeIntegral
#print axioms hasFDerivWithinAt_timeIntegral_of_contDiffOn
#print axioms extDerivWithin_timeIntegral
#print axioms contDiffOn_timeIntegral_nat
#print axioms contDiffOn_timeIntegral_infty

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01.Analytic
