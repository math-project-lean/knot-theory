import DR01CartanAlgebra
import DR01ParametricIntegralWithinSmooth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The integral Cartan identity on a domain with boundary

Time is the first coordinate and is integrated from 0 to 1.  All derivatives
are `fderivWithin` / `extDerivWithin` on the same product `Icc 0 1 ×ˢ s`.
The only analytical hypothesis on the coefficient form is `ContDiffOn`.
The integral identity and its zero-degree version are proved, not assumed.

For the actual GC12 direction (identity at 0, boundary point at 1), the
contracting operator is the negative of the time integral in this file.
Identification with the actual native SC01 coordinate forms remains the
responsibility of the geometric application.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open ContinuousAlternatingMap MeasureTheory Set
open scoped ContDiff Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01.Within

open Analytic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def spatialPartCLM (k : ℕ) :
    ((ℝ × E) [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin k]→L[ℝ] F :=
  compContinuousLinearMapCLM spatialInclusion

@[simp] theorem spatialPartCLM_apply (k : ℕ)
    (a : (ℝ × E) [⋀^Fin k]→L[ℝ] F) :
    spatialPartCLM k a = spatialComponent k a := rfl

/-- Cartan's time-component identity at the actual boundary of the product
domain, using the same within exterior derivative throughout. -/
theorem cartan_pointwise {s : Set E} (hus : UniqueDiffOn ℝ s) {k : ℕ}
    (a : ℝ × E → (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] F)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : E} (hx : x ∈ s)
    (ha : DifferentiableWithinAt ℝ a (Icc (0 : ℝ) 1 ×ˢ s) (t, x)) :
    extDerivWithin (fun y => timeComponent k (a (t, y))) s x +
      timeComponent (k + 1) (extDerivWithin a (Icc (0 : ℝ) 1 ×ˢ s) (t, x)) =
        spatialComponent (k + 1)
          (fderivWithin ℝ a (Icc (0 : ℝ) 1 ×ˢ s) (t, x) (1, 0)) := by
  have hpair : HasFDerivWithinAt (fun y : E => (t, y))
      (spatialInclusion (E := E)) s x :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).hasFDerivWithinAt
  have hmap : MapsTo (fun y : E => (t, y)) s (Icc (0 : ℝ) 1 ×ˢ s) :=
    fun _ hy => ⟨ht, hy⟩
  have hb : HasFDerivWithinAt (fun y => timeComponent k (a (t, y)))
      ((timeComponentCLM k).comp
        ((fderivWithin ℝ a (Icc (0 : ℝ) 1 ×ˢ s) (t, x)).comp spatialInclusion)) s x := by
    simpa only [Function.comp_def, timeComponentCLM_apply] using
      (timeComponentCLM (E := E) (F := F) k).hasFDerivAt.comp_hasFDerivWithinAt x
        (ha.hasFDerivWithinAt.comp x hpair hmap)
  rw [extDerivWithin, hb.fderivWithin (hus x hx)]
  exact (add_comm _ _).trans
    (timeComponent_alternatize k (fderivWithin ℝ a (Icc (0 : ℝ) 1 ×ˢ s) (t, x)))

theorem hasDerivWithinAt_spatialPart {s : Set E} {k : ℕ}
    (a : ℝ × E → (ℝ × E) [⋀^Fin k]→L[ℝ] F)
    {t : ℝ} {x : E} (hx : x ∈ s)
    (ha : DifferentiableWithinAt ℝ a (Icc (0 : ℝ) 1 ×ˢ s) (t, x)) :
    HasDerivWithinAt (fun u => spatialComponent k (a (u, x)))
      (spatialComponent k
        (fderivWithin ℝ a (Icc (0 : ℝ) 1 ×ˢ s) (t, x) (1, 0)))
      (Icc (0 : ℝ) 1) t := by
  have hpair : HasFDerivWithinAt (fun u : ℝ => (u, x))
      (ContinuousLinearMap.inl ℝ ℝ E) (Icc (0 : ℝ) 1) t :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).hasFDerivWithinAt
  have hmap : MapsTo (fun u : ℝ => (u, x)) (Icc (0 : ℝ) 1)
      (Icc (0 : ℝ) 1 ×ˢ s) := fun _ hu => ⟨hu, hx⟩
  have hd := (spatialPartCLM (E := E) (F := F) k).hasFDerivAt.comp_hasFDerivWithinAt t
    (ha.hasFDerivWithinAt.comp t hpair hmap)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, spatialPartCLM_apply] using hd.hasDerivWithinAt

theorem continuousOn_timeDerivative_spatialPart {s : Set E}
    (hus : UniqueDiffOn ℝ s) {k : ℕ}
    (a : ℝ × E → (ℝ × E) [⋀^Fin k]→L[ℝ] F)
    (ha : ContDiffOn ℝ 1 a (Icc (0 : ℝ) 1 ×ˢ s)) {x : E} (hx : x ∈ s) :
    ContinuousOn (fun t => spatialComponent k
      (fderivWithin ℝ a (Icc (0 : ℝ) 1 ×ˢ s) (t, x) (1, 0))) (Icc (0 : ℝ) 1) := by
  have hA := ha.continuousOn_fderivWithin (uniqueDiffOn_Icc_zero_one.prod hus) le_rfl
  have hAt : ContinuousOn
      (fun p => fderivWithin ℝ a (Icc (0 : ℝ) 1 ×ˢ s) p (1, 0))
      (Icc (0 : ℝ) 1 ×ˢ s) := hA.clm_apply continuousOn_const
  have hc := ((spatialPartCLM (E := E) (F := F) k).continuous.comp_continuousOn
    hAt).comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht, hx⟩)
  exact hc

/-- The fundamental theorem of calculus, including both actual endpoints of
the time interval, for the spatial component of every form degree. -/
theorem integral_timeDerivative_spatialPart [CompleteSpace F] {s : Set E}
    (hus : UniqueDiffOn ℝ s) {k : ℕ}
    (a : ℝ × E → (ℝ × E) [⋀^Fin k]→L[ℝ] F)
    (ha : ContDiffOn ℝ 1 a (Icc (0 : ℝ) 1 ×ˢ s)) {x : E} (hx : x ∈ s) :
    (∫ t in (0 : ℝ)..1, spatialComponent k
      (fderivWithin ℝ a (Icc (0 : ℝ) 1 ×ˢ s) (t, x) (1, 0))) =
      spatialComponent k (a (1, x)) - spatialComponent k (a (0, x)) := by
  have hc : ContinuousOn (fun t => spatialComponent k (a (t, x))) (Icc (0 : ℝ) 1) :=
    ((spatialPartCLM (E := E) (F := F) k).continuous.comp_continuousOn ha.continuousOn).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, hx⟩)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hc
  · intro t ht
    exact (hasDerivWithinAt_spatialPart a hx
      (ha.differentiableOn (by norm_num) (t, x) ⟨⟨ht.1.le, ht.2.le⟩, hx⟩)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
  · exact (continuousOn_timeDerivative_spatialPart hus a ha hx).intervalIntegrable_of_Icc
      (by norm_num)

/-- The positive-degree integral homotopy formula on the same product domain.
Its right side is the endpoint at 1 minus the endpoint at 0. -/
theorem cartan_integral [CompleteSpace F] {s : Set E}
    (hs : Convex ℝ s) (hus : UniqueDiffOn ℝ s) {k : ℕ}
    (a : ℝ × E → (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] F)
    (ha : ContDiffOn ℝ 1 a (Icc (0 : ℝ) 1 ×ˢ s)) {x : E} (hx : x ∈ s) :
    extDerivWithin (fun y => ∫ t in (0 : ℝ)..1, timeComponent k (a (t, y))) s x +
      (∫ t in (0 : ℝ)..1,
        timeComponent (k + 1) (extDerivWithin a (Icc (0 : ℝ) 1 ×ˢ s) (t, x))) =
      spatialComponent (k + 1) (a (1, x)) - spatialComponent (k + 1) (a (0, x)) := by
  let beta : E → ℝ → E [⋀^Fin k]→L[ℝ] F := fun y t => timeComponent k (a (t, y))
  have hb : ContDiffOn ℝ 1 (Function.uncurry beta) (s ×ˢ Icc (0 : ℝ) 1) := by
    exact (timeComponentCLM (E := E) (F := F) k).contDiff.comp_contDiffOn
      (ha.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun _ hp => ⟨hp.2, hp.1⟩))
  have hdint : IntervalIntegrable (fun t => spatialComponent (k + 1)
      (fderivWithin ℝ a (Icc (0 : ℝ) 1 ×ˢ s) (t, x) (1, 0))) volume 0 1 :=
    (continuousOn_timeDerivative_spatialPart hus a ha hx).intervalIntegrable_of_Icc
      (by norm_num)
  have hA := ha.continuousOn_fderivWithin (uniqueDiffOn_Icc_zero_one.prod hus) le_rfl
  have hc : ContinuousOn
      (fun t => timeComponent (k + 1) (extDerivWithin a (Icc (0 : ℝ) 1 ×ˢ s) (t, x)))
      (Icc (0 : ℝ) 1) := by
    exact ((timeComponentCLM (E := E) (F := F) (k + 1)).continuous.comp_continuousOn
      ((alternatizeUncurryFinCLM ℝ (ℝ × E) F).continuous.comp_continuousOn hA)).comp
        (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, hx⟩)
  have hcint : IntervalIntegrable
      (fun t => timeComponent (k + 1) (extDerivWithin a (Icc (0 : ℝ) 1 ×ˢ s) (t, x)))
      volume 0 1 := hc.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
  have hswap :
      (∫ t in (0 : ℝ)..1, extDerivWithin (fun y => timeComponent k (a (t, y))) s x) =
      (∫ t in (0 : ℝ)..1, spatialComponent (k + 1)
        (fderivWithin ℝ a (Icc (0 : ℝ) 1 ×ˢ s) (t, x) (1, 0))) -
      (∫ t in (0 : ℝ)..1,
        timeComponent (k + 1) (extDerivWithin a (Icc (0 : ℝ) 1 ×ˢ s) (t, x))) := by
    rw [← intervalIntegral.integral_sub hdint hcint]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
    exact eq_sub_of_add_eq (cartan_pointwise hus a ht' hx
      (ha.differentiableOn (by norm_num) (t, x) ⟨ht', hx⟩))
  change extDerivWithin (timeIntegral beta) s x + _ = _
  rw [extDerivWithin_timeIntegral hs hus beta hb hx]
  change (∫ t in (0 : ℝ)..1, extDerivWithin (fun y => timeComponent k (a (t, y))) s x) + _ = _
  rw [hswap, sub_add_cancel, integral_timeDerivative_spatialPart hus a ha hx]

/-- Zero-degree Cartan algebra has no spatial `dK` summand. -/
theorem timeComponent_zero_alternatize
    (A : (ℝ × E) →L[ℝ] (ℝ × E) [⋀^Fin 0]→L[ℝ] F) :
    timeComponent 0 (alternatizeUncurryFin A) = spatialComponent 0 (A (1, 0)) := by
  ext v
  simp [timeComponent_apply, spatialComponent_apply, alternatizeUncurryFin_apply]

/-- The zero-degree integral identity retains the endpoint constant term.
Vanishing at a boundary contraction point must be supplied by the relative
trace condition in the actual geometric application. -/
theorem cartan_integral_zero [CompleteSpace F] {s : Set E}
    (hus : UniqueDiffOn ℝ s)
    (a : ℝ × E → (ℝ × E) [⋀^Fin 0]→L[ℝ] F)
    (ha : ContDiffOn ℝ 1 a (Icc (0 : ℝ) 1 ×ˢ s)) {x : E} (hx : x ∈ s) :
    (∫ t in (0 : ℝ)..1,
      timeComponent 0 (extDerivWithin a (Icc (0 : ℝ) 1 ×ˢ s) (t, x))) =
      spatialComponent 0 (a (1, x)) - spatialComponent 0 (a (0, x)) := by
  simp_rw [extDerivWithin, timeComponent_zero_alternatize]
  exact integral_timeDerivative_spatialPart hus a ha hx

#print axioms cartan_pointwise
#print axioms integral_timeDerivative_spatialPart
#print axioms cartan_integral
#print axioms cartan_integral_zero

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01.Within
