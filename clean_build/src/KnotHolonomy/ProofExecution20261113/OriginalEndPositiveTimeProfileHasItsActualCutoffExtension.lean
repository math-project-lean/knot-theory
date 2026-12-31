import KnotHolonomy.FullContracts20261013.Completion
import KnotHolonomy.Family.KnotComplement
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real

noncomputable section

open Set Filter Function Topology Manifold
open scoped Manifold ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalEndPositiveTimeProfileHasItsActualCutoffExtension

universe u

variable {K : Representative} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev P (K : Representative) := KnotHolonomy.Family.KnotComplement.Complement K
private abbrev timeFirst := 𝓘(ℝ, ℝ).prod (𝓡 3)

private def timeGerm (t : ℝ) (ht : 0 < t) (s : ℝ) : Completion.PositiveTime :=
  if hs : 0 < s then ⟨s, hs⟩ else ⟨t, ht⟩

private theorem timeGerm_smooth {t : ℝ} (ht : 0 < t) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (timeGerm t ht) t := by
  apply (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen (timeGerm t ht) t).mp
  apply contMDiffAt_id.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  change 0 < s at hs
  simp [timeGerm, hs]

set_option backward.isDefEq.respectTransparency false in
private theorem smooth_time_derivative (x : ℝ → P K → E)
    (hx : ContMDiff timeFirst 𝓘(ℝ, E) ∞ (Function.uncurry x)) :
    ContMDiff timeFirst 𝓘(ℝ, E) ∞ (fun p : ℝ × P K => deriv (fun s => x s p.2) p.1) := by
  let g : (ℝ × P K) × ℝ → ℝ × P K := fun z => (z.2, z.1.2)
  have hg : ContMDiff (timeFirst.prod 𝓘(ℝ, ℝ)) timeFirst ∞ g :=
    contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)
  have hparam : ContMDiff (timeFirst.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (Function.uncurry (fun (p : ℝ × P K) s => x s p.2)) :=
    hx.comp hg
  intro p
  have htime : ContMDiffAt timeFirst 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × P K → ℝ) p :=
    contMDiffAt_fst
  have hone : ContMDiffAt timeFirst 𝓘(ℝ, ℝ) ∞ (fun _ : ℝ × P K => (1 : ℝ)) p :=
    contMDiffAt_const
  let F : ℝ × P K → ℝ → E := fun r s => x s r.2
  have hd := ContMDiffAt.mfderiv (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E))
    (J := timeFirst) (m := ∞) (n := ∞) F Prod.fst
    (hparam (p, p.1)) htime (by simp)
  simp +unfoldPartialApp only [inTangentCoordinates, inCoordinates_tangent_bundle_core_model_space] at hd
  have he : (fun r : ℝ × P K => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (F r) r.1) =
      (fun r : ℝ × P K => fderiv ℝ (F r) r.1) := by
    funext r
    rw [mfderiv_eq_fderiv]
    rfl
  rw [he] at hd
  convert hd.clm_apply hone using 1
  rfl

private theorem derivative_zero_on_left {g : ℝ → E} {t : ℝ} {v : E}
    (h : HasDerivAt g v t) (hz : ∀ s ∈ Iic t, g s = 0) : v = 0 := by
  have hc : HasDerivWithinAt g 0 (Iic t) t :=
    (hasDerivWithinAt_const t (Iic t) (0 : E)).congr_of_mem hz self_mem_Iic
  exact ((h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t)).symm.trans
    (hc.derivWithin (uniqueDiffWithinAt_Iic t)))

private theorem derivative_zero_on_right {g : ℝ → E} {t : ℝ} {v : E}
    (h : HasDerivAt g v t) (hz : ∀ s ∈ Ici t, g s = 0) : v = 0 := by
  have hc : HasDerivWithinAt g 0 (Ici t) t :=
    (hasDerivWithinAt_const t (Ici t) (0 : E)).congr_of_mem hz self_mem_Ici
  exact ((h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)).symm.trans
    (hc.derivWithin (uniqueDiffWithinAt_Ici t)))

/-- The original positive-time profile and the same real cutoff give smooth zero-extended
functions for the profile and its time derivative, with the same temporal and spatial zeros. -/
theorem originalEndPositiveTimeProfile_hasActualCutoffExtension
    (f : KnotHolonomy.Family.KnotComplement.Complement K × Completion.PositiveTime → E)
    (hf : ContMDiff Completion.ambientEndModel 𝓘(ℝ, E) ∞ f)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (lo hi : ℝ) (hlo : 0 < lo) (_hband : lo < hi)
    (hcut : ∀ t, t ∉ Ioo lo hi → χ t = 0) :
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let x := fun (t : ℝ) (q : P) => if ht : 0 < t then χ t • f (q, ⟨t, ht⟩) else 0
    let xDt := fun (t : ℝ) (q : P) =>
      if ht : 0 < t then
        χ t • deriv (fun s => f (q, if hs : 0 < s then ⟨s, hs⟩ else ⟨t, ht⟩)) t +
          deriv χ t • f (q, ⟨t, ht⟩)
      else 0
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E) ∞ (Function.uncurry x) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E) ∞ (Function.uncurry xDt) ∧
    Continuous (Function.uncurry x) ∧ Continuous (Function.uncurry xDt) ∧
    (∀ t q, HasDerivAt (fun s => x s q) (xDt t q) t) ∧
    (∀ t, t ∉ Ioo lo hi → ∀ q, x t q = 0 ∧ xDt t q = 0) ∧
    ∀ C : Set P, (∀ p, p.1 ∉ C → f p = 0) →
      ∀ t q, q ∉ C → x t q = 0 ∧ xDt t q = 0 := by
  intro _ x xDt
  have hb0 : ∀ t, t ∉ Ioo lo hi → ∀ q, x t q = 0 := by
    intro t ht q
    by_cases ht₀ : 0 < t <;> simp [x, ht₀, hcut t ht]
  have hx : ContMDiff timeFirst 𝓘(ℝ, E) ∞ (Function.uncurry x) := by
    intro p
    by_cases ht : 0 < p.1
    · let g : ℝ × P K → P K × Completion.PositiveTime :=
        fun z => (z.2, timeGerm p.1 ht z.1)
      have hg : ContMDiffAt timeFirst Completion.ambientEndModel ∞ g p :=
        contMDiffAt_snd.prodMk ((timeGerm_smooth ht).comp p contMDiffAt_fst)
      have hχp : ContMDiffAt timeFirst 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × P K => χ z.1) p :=
        (hχ.contMDiff.contMDiffAt : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ χ p.1).comp p
          contMDiffAt_fst
      apply (hχp.smul ((hf (g p)).comp p hg)).congr_of_eventuallyEq
      have hnear : ∀ᶠ z : ℝ × P K in 𝓝 p, z.1 ∈ Ioi 0 :=
        (continuous_fst.tendsto p).eventually (Ioi_mem_nhds ht)
      filter_upwards [hnear] with z hz
      change 0 < z.1 at hz
      simp [Function.uncurry, x, g, timeGerm, hz]
    · apply (contMDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      have hnear : ∀ᶠ z : ℝ × P K in 𝓝 p, z.1 ∈ Iio lo :=
        (continuous_fst.tendsto p).eventually (Iio_mem_nhds ((le_of_not_gt ht).trans_lt hlo))
      filter_upwards [hnear] with z hz
      exact hb0 z.1 (fun h => (not_lt_of_ge (le_of_lt hz)) h.1) z.2
  have hderiv : ∀ t (q : P K), HasDerivAt (fun s => x s q) (xDt t q) t := by
    intro t q
    by_cases ht : 0 < t
    · let g : ℝ → E := fun s => f (q, timeGerm t ht s)
      have hlift : ContMDiffAt 𝓘(ℝ, ℝ) Completion.ambientEndModel ∞
          (fun s => (q, timeGerm t ht s)) t :=
        contMDiffAt_const.prodMk (timeGerm_smooth ht)
      have hg : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ g t :=
        (hf (q, timeGerm t ht t)).comp t hlift
      have hχ' : HasDerivAt χ (deriv χ t) t := (hχ.differentiable (by simp) t).hasDerivAt
      have hg' : HasDerivAt g (deriv g t) t := (hg.contDiffAt.differentiableAt (by simp)).hasDerivAt
      have hprod := (hχ'.smul hg').congr_of_eventuallyEq
        (f₁ := fun s => x s q) (by
          filter_upwards [Ioi_mem_nhds ht] with s hs
          change 0 < s at hs
          simp [x, g, timeGerm, hs])
      simpa [xDt, ht, g, timeGerm] using hprod
    · have heq : (fun s => x s q) =ᶠ[𝓝 t] (fun _ => (0 : E)) := by
        filter_upwards [Iio_mem_nhds ((le_of_not_gt ht).trans_lt hlo)] with s hs
        exact hb0 s (fun h => (not_lt_of_ge (le_of_lt hs)) h.1) q
      simpa [xDt, ht] using (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq heq
  have hxDt : ContMDiff timeFirst 𝓘(ℝ, E) ∞ (Function.uncurry xDt) := by
    have heq : Function.uncurry xDt = fun p : ℝ × P K => deriv (fun s => x s p.2) p.1 := by
      funext p
      exact (hderiv p.1 p.2).deriv.symm
    rw [heq]
    exact smooth_time_derivative x hx
  refine ⟨hx, hxDt, hx.continuous, hxDt.continuous, hderiv, ?_, ?_⟩
  · intro t ht q
    refine ⟨hb0 t ht q, ?_⟩
    by_cases hlt : t ≤ lo
    · apply derivative_zero_on_left (hderiv t q)
      intro s hs
      exact hb0 s (fun h => (not_lt_of_ge (hs.trans hlt)) h.1) q
    · have hgt : hi ≤ t := le_of_not_gt fun h => ht ⟨lt_of_not_ge hlt, h⟩
      apply derivative_zero_on_right (hderiv t q)
      intro s hs
      exact hb0 s (fun h => (not_lt_of_ge (hgt.trans hs)) h.2) q
  · intro C hC t q hq
    have hzero : ∀ s, x s q = 0 := by
      intro s
      by_cases hs : 0 < s <;> simp [x, hs, hC (q, _) hq]
    exact ⟨hzero t, derivative_zero_on_left (hderiv t q) (fun s _ => hzero s)⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndPositiveTimeProfileHasItsActualCutoffExtension
