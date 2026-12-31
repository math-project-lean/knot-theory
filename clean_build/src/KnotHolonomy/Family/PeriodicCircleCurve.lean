import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.SmoothEmbedding
import KnotHolonomy.Unknotting.CircleRegularity
import KnotHolonomy.Unknotting.DiagramEquivalence.CurveImmersion

/-!
# Smooth descent of actual real periodic curves to the actual unit circle

The circle map is the quotient lift through `AddCircle.homeomorphCircle`.
Its smoothness is proved in rotated local logarithm coordinates. No circle
smoothness, immersion, or embedding certificate is supplied as an input.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Family.PeriodicCircleCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S : ℝ} {Γ : ℝ → E}

/-- The actual quotient descent to the unit circle. -/
def descend (hS : 0 < S) (hΓ : Function.Periodic Γ S) : Circle → E :=
  hΓ.lift ∘ (AddCircle.homeomorphCircle hS.ne').symm

/-- The descended curve reproduces the original real curve with its actual clock. -/
theorem descend_scaled_exp (hS : 0 < S) (hΓ : Function.Periodic Γ S) (t : ℝ) :
    descend hS hΓ (Circle.exp (2 * Real.pi / S * t)) = Γ t := by
  have he : AddCircle.homeomorphCircle hS.ne' (t : AddCircle S) =
      Circle.exp (2 * Real.pi / S * t) := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  rw [← he]
  simp [descend]

/-- Rotating a point to `1` supplies a genuine local logarithm coordinate. -/
theorem descend_rotated_arg (hS : 0 < S) (hΓ : Function.Periodic Γ S) (t : ℝ)
    (z : Circle) :
    descend hS hΓ z = Γ (t + S / (2 * Real.pi) *
      Complex.arg ((Circle.exp (2 * Real.pi / S * t))⁻¹ * z : Circle)) := by
  rw [← descend_scaled_exp hS hΓ]
  congr 1
  rw [mul_add, Circle.exp_add]
  have hs : 2 * Real.pi / S * (S / (2 * Real.pi) *
      Complex.arg ((Circle.exp (2 * Real.pi / S * t))⁻¹ * z : Circle)) =
      Complex.arg ((Circle.exp (2 * Real.pi / S * t))⁻¹ * z : Circle) := by
    field_simp
  rw [hs, Circle.exp_arg]
  simp

/-- Real smoothness and actual periodicity imply smoothness on the actual circle. -/
theorem descend_contMDiff (hS : 0 < S) (hΓ : Function.Periodic Γ S)
    (hsmooth : ContDiff ℝ ∞ Γ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ (descend hS hΓ) := by
  intro p
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective p
  let t : ℝ := S / (2 * Real.pi) * θ
  have ht : Circle.exp (2 * Real.pi / S * t) = Circle.exp θ := by
    congr 1
    dsimp [t]
    field_simp
  let q : Circle → Circle := fun z => (Circle.exp θ)⁻¹ * z
  have hq : ContMDiff (𝓡 1) (𝓡 1) ∞ q := contMDiff_const.mul contMDiff_id
  haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hqc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z => (q z : ℂ)) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp hq
  have hlog : ContDiffAt ℝ ∞ Complex.log (q (Circle.exp θ) : ℂ) := by
    have hh := (Complex.contDiffAt_log (n := ∞) Complex.one_mem_slitPlane).restrict_scalars ℝ
    simpa [q] using hh
  have harg : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun z => Complex.arg (q z : ℂ)) (Circle.exp θ) := by
    have hh := Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp (Circle.exp θ)
      (hlog.contMDiffAt.comp (Circle.exp θ) (hqc.contMDiffAt))
    simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using hh
  have hcoord : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun z => t + S / (2 * Real.pi) * Complex.arg (q z : ℂ)) (Circle.exp θ) :=
    by
      have haff : ContDiff ℝ ∞ (fun x : ℝ => t + S / (2 * Real.pi) * x) :=
        contDiff_const.add (contDiff_const.mul contDiff_id)
      exact haff.contMDiff.contMDiffAt.comp _ harg
  have hcomp := hsmooth.contMDiff.contMDiffAt.comp (Circle.exp θ) hcoord
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [] with z
  exact (descend_rotated_arg hS hΓ t z).trans (by rw [ht]; rfl)





/-- Standard angular form of the actual clock relation. -/
theorem descend_exp (hS : 0 < S) (hΓ : Function.Periodic Γ S) (θ : ℝ) :
    descend hS hΓ (Circle.exp θ) = Γ (S / (2 * Real.pi) * θ) := by
  have hh := descend_scaled_exp hS hΓ (S / (2 * Real.pi) * θ)
  have hθ : 2 * Real.pi / S * (S / (2 * Real.pi) * θ) = θ := by field_simp
  simpa only [hθ] using hh

/-- The actual scaled exponential source curve is smooth. -/
theorem scaled_exp_contMDiff (S : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t : ℝ => Circle.exp (2 * Real.pi / S * t)) :=
  contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff

/-- Every actual circle point is reached by the scaled exponential clock. -/
theorem scaled_exp_surjective (hS : 0 < S) :
    Function.Surjective (fun t : ℝ => Circle.exp (2 * Real.pi / S * t)) := by
  intro p
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective p
  refine ⟨S / (2 * Real.pi) * θ, ?_⟩
  congr 1
  field_simp

variable [FiniteDimensional ℝ E]

/-- Nonzero actual real derivatives force differential immersion on the circle. -/
theorem descend_isDiffImmersionAt (hS : 0 < S) (hΓ : Function.Periodic Γ S)
    (hsmooth : ContDiff ℝ ∞ Γ) (hreg : ∀ t, deriv Γ t ≠ 0) (p : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) (descend hS hΓ) p := by
  obtain ⟨t, rfl⟩ := scaled_exp_surjective hS p
  have hv : HasDerivAt ((descend hS hΓ) ∘
      (fun t : ℝ => Circle.exp (2 * Real.pi / S * t))) (deriv Γ t) t := by
    have he : (descend hS hΓ) ∘
        (fun t : ℝ => Circle.exp (2 * Real.pi / S * t)) = Γ := by
      funext u
      exact descend_scaled_exp hS hΓ u
    rw [he]
    exact (hsmooth.differentiable (by simp) t).hasDerivAt
  exact KnotHolonomy.Unknotting.circle_isDiffImmersionAt_of_hasDerivAt_comp
    (γ := fun t : ℝ => Circle.exp (2 * Real.pi / S * t)) (t := t)
    ((descend_contMDiff hS hΓ hsmooth).mdifferentiable (by simp) _)
    ((scaled_exp_contMDiff S).mdifferentiable (by simp) t) hv (hreg t)

/-- The descended actual curve admits genuine immersion charts. -/
theorem descend_isImmersion (hS : 0 < S) (hΓ : Function.Periodic Γ S)
    (hsmooth : ContDiff ℝ ∞ Γ) (hreg : ∀ t, deriv Γ t ≠ 0) :
    Manifold.IsImmersion (𝓡 1) 𝓘(ℝ, E) ∞ (descend hS hΓ) :=
  KnotHolonomy.Unknotting.DiagramEquivalence.circle_isImmersion_of_isDiffImmersionAt
    (descend_contMDiff hS hΓ hsmooth) (descend_isDiffImmersionAt hS hΓ hsmooth hreg)

/-- Injectivity modulo the actual period gives injectivity on the actual circle. -/
theorem descend_injective (hS : 0 < S) (hΓ : Function.Periodic Γ S)
    (hinj : ∀ t u, Γ t = Γ u → ∃ n : ℤ, t = u + n • S) :
    Function.Injective (descend hS hΓ) := by
  intro p q hpq
  obtain ⟨t, rfl⟩ := scaled_exp_surjective hS p
  obtain ⟨u, rfl⟩ := scaled_exp_surjective hS q
  obtain ⟨n, hn⟩ := hinj t u (by simpa only [descend_scaled_exp] using hpq)
  apply Circle.exp_eq_exp.mpr
  refine ⟨n, ?_⟩
  rw [hn, mul_add]
  simp only [zsmul_eq_mul]
  field_simp

/-- Actual smoothness, nonzero derivatives, and period-class injectivity yield
Mathlib's genuine smooth embedding, using compactness of the actual circle. -/
theorem descend_isSmoothEmbedding (hS : 0 < S) (hΓ : Function.Periodic Γ S)
    (hsmooth : ContDiff ℝ ∞ Γ) (hreg : ∀ t, deriv Γ t ≠ 0)
    (hinj : ∀ t u, Γ t = Γ u → ∃ n : ℤ, t = u + n • S) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (descend hS hΓ) :=
  ⟨descend_isImmersion hS hΓ hsmooth hreg,
    ((descend_contMDiff hS hΓ hsmooth).continuous.isClosedEmbedding
      (descend_injective hS hΓ hinj)).isEmbedding⟩

/-- A concrete periodizer, with the half-open fundamental domain `[0,S)`. -/
def periodize (hS : 0 < S) (Γ : ℝ → E) : ℝ → E := fun t => Γ (toIcoMod hS 0 t)

theorem periodize_periodic (hS : 0 < S) (Γ : ℝ → E) :
    Function.Periodic (periodize hS Γ) S := by
  intro t
  simp only [periodize, toIcoMod_add_right]

theorem periodize_eq_on_Ico (hS : 0 < S) (Γ : ℝ → E) {t : ℝ} (ht : t ∈ Ico 0 S) :
    periodize hS Γ t = Γ t := by
  rw [periodize, (toIcoMod_eq_self hS).mpr (by simpa using ht)]

/-- Away from the seam the periodizer agrees locally with the original curve;
at the seam a proved collar equality supplies the same local agreement. -/
theorem periodize_eventuallyEq_raw (hS : 0 < S) {δ : ℝ} (hδ : 0 < δ)
    (hseam : ∀ t ∈ Ioo (-δ) δ, Γ (t + S) = Γ t)
    {r : ℝ} (hr : r ∈ Ico 0 S) : periodize hS Γ =ᶠ[𝓝 r] Γ := by
  by_cases hr0 : r = 0
  · subst r
    let ε : ℝ := min δ S
    have hε : 0 < ε := lt_min hδ hS
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with t ht
    by_cases ht0 : 0 ≤ t
    · exact periodize_eq_on_Ico hS Γ ⟨ht0, lt_of_lt_of_le ht.2 (min_le_right δ S)⟩
    · have htmod : toIcoMod hS 0 t = t + S := by
        apply (toIcoMod_eq_iff hS).mpr
        refine ⟨?_, -1, ?_⟩
        · simp only [mem_Ico, zero_add]
          constructor
          · dsimp [ε] at ht
            linarith [ht.1, min_le_right δ S]
          · linarith
        · simp
      rw [periodize, htmod]
      apply hseam
      constructor <;> dsimp [ε] at ht
      · linarith [ht.1, min_le_left δ S]
      · exact lt_of_lt_of_le ht.2 (min_le_left δ S)
  · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    filter_upwards [Ioo_mem_nhds hrpos hr.2] with t ht
    exact periodize_eq_on_Ico hS Γ ⟨ht.1.le, ht.2⟩

/-- Every point has a genuine local smooth representative of the raw curve.
The shift is an actual integral multiple of the period. -/
theorem periodize_eventuallyEq_translate (hS : 0 < S) {δ : ℝ} (hδ : 0 < δ)
    (hseam : ∀ t ∈ Ioo (-δ) δ, Γ (t + S) = Γ t) (x : ℝ) :
    periodize hS Γ =ᶠ[𝓝 x] (fun u => Γ (u - toIcoDiv hS 0 x • S)) := by
  have hr : toIcoMod hS 0 x ∈ Ico 0 S := by
    simpa only [zero_add] using toIcoMod_mem_Ico hS 0 x
  have hloc := periodize_eventuallyEq_raw hS hδ hseam hr
  have htend : Tendsto (fun u : ℝ => u - toIcoDiv hS 0 x • S)
      (𝓝 x) (𝓝 (toIcoMod hS 0 x)) := by
    exact (continuousAt_id.sub continuousAt_const).tendsto
  filter_upwards [hloc.comp_tendsto htend] with u hu
  have hp := (periodize_periodic hS Γ).zsmul (-(toIcoDiv hS 0 x)) u
  have hp' : periodize hS Γ u = periodize hS Γ (u - toIcoDiv hS 0 x • S) := by
    simpa only [neg_zsmul, sub_eq_add_neg] using hp.symm
  exact hp'.trans hu

/-- Matching on a whole seam collar proves actual global smoothness of the
periodization, without any desired smoothness certificate as input. -/
theorem periodize_contDiff (hS : 0 < S) (hsmooth : ContDiff ℝ ∞ Γ)
    {δ : ℝ} (hδ : 0 < δ) (hseam : ∀ t ∈ Ioo (-δ) δ, Γ (t + S) = Γ t) :
    ContDiff ℝ ∞ (periodize hS Γ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hh : ContDiff ℝ ∞ (fun u => Γ (u - toIcoDiv hS 0 x • S)) :=
    hsmooth.comp (contDiff_id.sub contDiff_const)
  exact hh.contDiffAt.congr_of_eventuallyEq
    (periodize_eventuallyEq_translate hS hδ hseam x)

/-- The periodized derivative is exactly the raw derivative at its fundamental
representative, including the seam. -/
theorem periodize_hasDerivAt (hS : 0 < S) (hsmooth : ContDiff ℝ ∞ Γ)
    {δ : ℝ} (hδ : 0 < δ) (hseam : ∀ t ∈ Ioo (-δ) δ, Γ (t + S) = Γ t) (x : ℝ) :
    HasDerivAt (periodize hS Γ) (deriv Γ (toIcoMod hS 0 x)) x := by
  have hd := (hsmooth.differentiable (by simp) (toIcoMod hS 0 x)).hasDerivAt
  have hh := hd.scomp_of_eq (h := fun u : ℝ => u - toIcoDiv hS 0 x • S) x
    ((hasDerivAt_id x).sub_const (toIcoDiv hS 0 x • S)) rfl
  have hh' : HasDerivAt (fun u => Γ (u - toIcoDiv hS 0 x • S))
      (deriv Γ (toIcoMod hS 0 x)) x := by simpa only [one_smul, Function.comp_def] using hh
  exact hh'.congr_of_eventuallyEq (periodize_eventuallyEq_translate hS hδ hseam x)

theorem periodize_deriv (hS : 0 < S) (hsmooth : ContDiff ℝ ∞ Γ)
    {δ : ℝ} (hδ : 0 < δ) (hseam : ∀ t ∈ Ioo (-δ) δ, Γ (t + S) = Γ t) (x : ℝ) :
    deriv (periodize hS Γ) x = deriv Γ (toIcoMod hS 0 x) :=
  (periodize_hasDerivAt hS hsmooth hδ hseam x).deriv

/-- Raw injectivity on the half-open domain gives exact injectivity modulo the
period for the periodized real curve. -/
theorem periodize_injective_mod (hS : 0 < S) (hinj : Set.InjOn Γ (Ico 0 S))
    {t u : ℝ} (h : periodize hS Γ t = periodize hS Γ u) :
    ∃ n : ℤ, t = u + n • S := by
  have ht : toIcoMod hS 0 t ∈ Ico 0 S := by
    simpa only [zero_add] using toIcoMod_mem_Ico hS 0 t
  have hu : toIcoMod hS 0 u ∈ Ico 0 S := by
    simpa only [zero_add] using toIcoMod_mem_Ico hS 0 u
  have hmod : toIcoMod hS 0 t = toIcoMod hS 0 u := hinj ht hu h
  refine ⟨toIcoDiv hS 0 t - toIcoDiv hS 0 u, ?_⟩
  have htt := toIcoMod_add_toIcoDiv_zsmul hS 0 t
  have huu := toIcoMod_add_toIcoDiv_zsmul hS 0 u
  rw [hmod] at htt
  rw [sub_zsmul]
  linarith

/-- Concrete raw smoothness, a proved seam collar, nonzero derivatives on
`[0,S)`, and raw injectivity there produce a genuine smooth circle embedding. -/
theorem periodize_descend_isSmoothEmbedding (hS : 0 < S) (hsmooth : ContDiff ℝ ∞ Γ)
    {δ : ℝ} (hδ : 0 < δ) (hseam : ∀ t ∈ Ioo (-δ) δ, Γ (t + S) = Γ t)
    (hreg : ∀ t ∈ Ico 0 S, deriv Γ t ≠ 0) (hinj : Set.InjOn Γ (Ico 0 S)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞
      (descend hS (periodize_periodic hS Γ)) := by
  apply descend_isSmoothEmbedding hS (periodize_periodic hS Γ)
    (periodize_contDiff hS hsmooth hδ hseam)
  · intro x
    rw [periodize_deriv hS hsmooth hδ hseam]
    apply hreg
    simpa only [zero_add] using toIcoMod_mem_Ico hS 0 x
  · intro t u h
    exact periodize_injective_mod hS hinj h

end KnotHolonomy.Family.PeriodicCircleCurve



