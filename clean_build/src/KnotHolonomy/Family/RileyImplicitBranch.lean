import KnotHolonomy.RileyChamber
import KnotHolonomy.Family.SU2Characters
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic

/-!
# A genuine smooth local physical Riley branch

Joint analytic smoothness is proved from polynomial evaluation and cosine.
The y-partial is invertible because the previously proved physical-root
derivative is negative. Mathlib's actual implicit function theorem constructs
the branch. No differentiability or branch-existence conclusion is assumed.
Actual knot-exterior deformation cohomology and flat connections are separate.
-/

noncomputable section
namespace KnotHolonomy.Family.RileyImplicitBranch
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

@[fun_prop] theorem chebyshevS_contDiff (n : ℤ) :
    ContDiff ℝ ω (chebyshevS n) := by
  have hp : ∀ P : Polynomial ℝ, ContDiff ℝ ω (fun x : ℝ => P.eval x) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simpa using hP.add hQ
    | monomial k a =>
      simp only [Polynomial.eval_monomial]
      fun_prop
  change ContDiff ℝ ω (fun x : ℝ => (Polynomial.Chebyshev.S ℝ n).eval x)
  exact hp (Polynomial.Chebyshev.S ℝ n)

@[fun_prop] theorem rileyF_scalar_contDiff (m : ℤ) (X : ℝ) :
    ContDiff ℝ ω (rileyF m X) := by
  unfold rileyF rileyTau rileyMu
  fun_prop

def equation (m : ℤ) (p : ℝ × ℝ) : ℝ :=
  rileyF m (4 * Real.cos p.1 ^ 2) p.2

@[fun_prop] theorem equation_contDiff (m : ℤ) : ContDiff ℝ ω (equation m) := by
  unfold equation rileyF rileyTau rileyMu
  fun_prop

def partialY (m : ℤ) (theta y : ℝ) : ℝ →L[ℝ] ℝ :=
  fderiv ℝ (equation m) (theta, y) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ

theorem partialY_eq_scalar_fderiv (m : ℤ) (theta y : ℝ) :
    partialY m theta y = fderiv ℝ (rileyF m (4 * Real.cos theta ^ 2)) y := by
  have hf := (equation_contDiff m).differentiable (by simp)
  have hc := (hf (theta, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right theta y)
  change HasFDerivAt (rileyF m (4 * Real.cos theta ^ 2)) (partialY m theta y) y at hc
  exact hc.fderiv.symm

lemma spanSingleton_isInvertible {d : ℝ} (hd : d ≠ 0) :
    (ContinuousLinearMap.toSpanSingleton ℝ d).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℝ d⁻¹)
  · ext
    simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hd]
  · ext
    simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hd]

/-- Only the numerical physical-root inputs; no smooth branch is a field. -/
structure Point (m : ℕ) (hm : 2 ≤ m) where
  theta : ℝ
  y : ℝ
  birth_lt : Real.arcsin (1 / (2 * (m : ℝ))) < theta
  upper : theta ≤ 1 / (m : ℝ)
  physical : y ∈ Ioo (4 * Real.cos theta ^ 2 - 2) 2
  root : rileyF (m : ℤ) (4 * Real.cos theta ^ 2) y = 0

namespace Point
variable {m : ℕ} {hm : 2 ≤ m}

theorem theta_pos (p : Point m hm) : 0 < p.theta :=
  (rileyF_upper_neg_of_birth_lt m hm p.birth_lt p.upper).1

theorem partialY_isInvertible (p : Point m hm) :
    (partialY (m : ℤ) p.theta p.y).IsInvertible := by
  rw [partialY_eq_scalar_fderiv, ← toSpanSingleton_deriv]
  apply spanSingleton_isInvertible
  exact ne_of_lt (rileyF_deriv_neg_at_physical_root m hm p.theta_pos p.upper p.physical p.root)

/-- The actual Mathlib implicit function of the proved analytic equation. -/
def branch (p : Point m hm) : ℝ → ℝ :=
  ((equation_contDiff (m : ℤ)).contDiffAt (x := (p.theta, p.y))).implicitFunction
    (by simp) p.partialY_isInvertible

theorem branch_self (p : Point m hm) : p.branch p.theta = p.y :=
  ContDiffAt.implicitFunction_apply_self _ _ _

theorem branch_contDiffAt_analytic (p : Point m hm) :
    ContDiffAt ℝ ω p.branch p.theta :=
  ContDiffAt.contDiffAt_implicitFunction _ _ _

theorem branch_contDiffAt (p : Point m hm) :
    ContDiffAt ℝ ∞ p.branch p.theta :=
  p.branch_contDiffAt_analytic.of_le (by simp)

theorem branch_root_eventually (p : Point m hm) :
    ∀ᶠ theta in 𝓝 p.theta,
      rileyF (m : ℤ) (4 * Real.cos theta ^ 2) (p.branch theta) = 0 := by
  have h := ((equation_contDiff (m : ℤ)).contDiffAt (x := (p.theta, p.y))).eventually_apply_implicitFunction (by simp) p.partialY_isInvertible
  simpa [branch, equation, p.root] using h

theorem branch_local_root_iff (p : Point m hm) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (p.theta, p.y),
      rileyF (m : ℤ) (4 * Real.cos q.1 ^ 2) q.2 = 0 ↔ p.branch q.1 = q.2 := by
  have h := ((equation_contDiff (m : ℤ)).contDiffAt (x := (p.theta, p.y))).eventually_apply_eq_iff_implicitFunction (by simp) p.partialY_isInvertible
  simpa [branch, equation, p.root] using h

theorem branch_physical_eventually (p : Point m hm) :
    ∀ᶠ theta in 𝓝 p.theta, p.branch theta ∈ Ioo (4 * Real.cos theta ^ 2 - 2) 2 := by
  have hc : ContinuousAt p.branch p.theta := p.branch_contDiffAt.continuousAt
  have hp : ContinuousAt (fun theta : ℝ => (4 * Real.cos theta ^ 2 - 2, p.branch theta))
      p.theta := by fun_prop
  have ho : IsOpen {q : ℝ × ℝ | q.1 < q.2} := isOpen_lt continuous_fst continuous_snd
  have hl : (4 * Real.cos p.theta ^ 2 - 2, p.branch p.theta) ∈
      {q : ℝ × ℝ | q.1 < q.2} := by
    simpa [branch_self] using p.physical.1
  have helo := hp.tendsto.eventually (ho.mem_nhds hl)
  have hehi := hc.tendsto.eventually
    (isOpen_Iio.mem_nhds (show p.branch p.theta ∈ Iio (2 : ℝ) by
      simpa [branch_self] using p.physical.2))
  filter_upwards [helo, hehi] with theta hlo hhi
  exact ⟨hlo, hhi⟩

/-- One actual open neighborhood on which the implicit branch is C-infinity,
a root, and inside the strict physical strip. Analytic order supplies the
common smooth neighborhood, rather than an unsupported infinity-germ step. -/
theorem exists_smooth_branch_neighborhood (p : Point m hm) :
    ∃ s : Set ℝ, IsOpen s ∧ p.theta ∈ s ∧ ContDiffOn ℝ ∞ p.branch s ∧
      ∀ theta ∈ s, rileyF (m : ℤ) (4 * Real.cos theta ^ 2) (p.branch theta) = 0 ∧
        p.branch theta ∈ Ioo (4 * Real.cos theta ^ 2 - 2) 2 := by
  obtain ⟨u, hu, hsu⟩ := p.branch_contDiffAt_analytic.contDiffOn (m := ∞) (by simp)
    (by intro _; rfl)
  have he : {theta | theta ∈ u ∧
      rileyF (m : ℤ) (4 * Real.cos theta ^ 2) (p.branch theta) = 0 ∧
      p.branch theta ∈ Ioo (4 * Real.cos theta ^ 2 - 2) 2} ∈ 𝓝 p.theta := by
    filter_upwards [hu, p.branch_root_eventually, p.branch_physical_eventually]
      with theta htu hr hp
    exact ⟨htu, hr, hp⟩
  obtain ⟨s, hs, hso, hps⟩ := mem_nhds_iff.mp he
  refine ⟨s, hso, hps, hsu.mono (fun theta ht => (hs ht).1), ?_⟩
  exact fun theta ht => (hs ht).2

/-- The actual IFT gives an open graph neighborhood with the full local
root equivalence, not merely a one-sided equation. -/
theorem exists_open_graph_neighborhood (p : Point m hm) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (p.theta, p.y) ∈ V ∧
      ∀ q ∈ V, rileyF (m : ℤ) (4 * Real.cos q.1 ^ 2) q.2 = 0 ↔
        p.branch q.1 = q.2 := by
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp p.branch_local_root_iff
  exact ⟨V, hVo, hpV, fun q hq => hV hq⟩

/-- On the known physical chamber the locally constructed branch agrees with
every physical Riley root, by the previously proved actual scalar uniqueness. -/
theorem branch_eq_of_physical_root_eventually (p : Point m hm) :
    ∀ᶠ theta in 𝓝 p.theta, ∀ y : ℝ,
      Real.arcsin (1 / (2 * (m : ℝ))) < theta →
      theta ≤ 1 / (m : ℝ) →
      y ∈ Ioo (4 * Real.cos theta ^ 2 - 2) 2 →
      rileyF (m : ℤ) (4 * Real.cos theta ^ 2) y = 0 →
      y = p.branch theta := by
  filter_upwards [p.branch_root_eventually, p.branch_physical_eventually] with theta hr hp
  intro y hb hu hy hyr
  obtain ⟨z, hz, hzuniq⟩ := riley_existsUnique_physical_root m hm hb hu
  exact (hzuniq y ⟨hy, hyr⟩).trans (hzuniq (p.branch theta) ⟨hp, hr⟩).symm


theorem theta_lt_half_pi (p : Point m hm) : p.theta < Real.pi / 2 := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hupper : 1 / (m : ℝ) ≤ (1 : ℝ) / 2 := by
    apply (div_le_div_iff₀ hmpos (by norm_num : (0 : ℝ) < 2)).mpr
    linarith
  linarith [p.upper, Real.pi_gt_three]


@[fun_prop] theorem real_embedding_contDiff :
    ContDiff ℝ ω (Complex.ofReal : ℝ → ℂ) := by
  change ContDiff ℝ ω (Complex.ofRealCLM : ℝ → ℂ)
  exact Complex.ofRealCLM.contDiff

@[fun_prop] theorem complex_conjugation_contDiff :
    ContDiff ℝ ω (starRingEnd ℂ : ℂ → ℂ) := by
  change ContDiff ℝ ω (Complex.conjCLE : ℂ → ℂ)
  exact Complex.conjCLE.contDiff

@[fun_prop] theorem canonical_meridian_contDiff :
    ContDiff ℝ ω SU2Characters.meridianMatrix := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    dsimp [SU2Characters.meridianMatrix, diagonalMeridian]
  all_goals fun_prop

def canonicalPartnerCurve (p : Point m hm) (theta : ℝ) : SU2Characters.CMatrix :=
  SU2Characters.partnerMatrix theta (p.branch theta)

/-- The actual implicit root produces a locally analytic canonical SU(2)
matrix curve. The square root is used only where its argument is positive. -/
theorem canonicalPartnerCurve_contDiffAt_analytic (p : Point m hm) :
    ContDiffAt ℝ ω p.canonicalPartnerCurve p.theta := by
  have hb := p.branch_contDiffAt_analytic
  have hd : 4 - 4 * Real.cos p.theta ^ 2 ≠ 0 :=
    ne_of_gt (SU2Characters.coordinate_denominator_pos p.theta_pos p.theta_lt_half_pi.le)
  have hc : ContDiffAt ℝ ω
      (fun theta => SU2Characters.coordinate theta (p.branch theta)) p.theta := by
    unfold SU2Characters.coordinate
    fun_prop
  have hq : |SU2Characters.coordinate p.theta (p.branch p.theta)| < 1 := by
    rw [p.branch_self]
    exact SU2Characters.coordinate_abs_lt_one p.theta_pos p.theta_lt_half_pi.le
      p.physical.1 p.physical.2
  have ha : 1 - SU2Characters.coordinate p.theta (p.branch p.theta) ^ 2 ≠ 0 := by
    have := (sq_lt_one_iff_abs_lt_one _).mpr hq
    linarith
  have hr : ContDiffAt ℝ ω
      (fun theta => SU2Characters.radius theta (p.branch theta)) p.theta := by
    unfold SU2Characters.radius
    exact (contDiffAt_const.sub (hc.pow 2)).sqrt ha
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    dsimp [canonicalPartnerCurve, SU2Characters.partnerMatrix]
  all_goals fun_prop

theorem canonicalPartnerCurve_contDiffAt (p : Point m hm) :
    ContDiffAt ℝ ∞ p.canonicalPartnerCurve p.theta :=
  p.canonicalPartnerCurve_contDiffAt_analytic.of_le (by simp)

/-- On one actual open neighborhood both canonical matrix curves are C∞,
satisfy the Riley root equation, and take values in the genuine SU(2) group.
This is matrix-valued smoothness; exterior/flat-connection realization is separate. -/
theorem exists_smooth_canonical_matrix_neighborhood (p : Point m hm) :
    ∃ s : Set ℝ, IsOpen s ∧ p.theta ∈ s ∧
      ContDiffOn ℝ ∞ SU2Characters.meridianMatrix s ∧
      ContDiffOn ℝ ∞ p.canonicalPartnerCurve s ∧
      ∀ theta ∈ s,
        rileyF (m : ℤ) (4 * Real.cos theta ^ 2) (p.branch theta) = 0 ∧
        SU2Characters.meridianMatrix theta ∈ SU2Characters.SU2 ∧
        p.canonicalPartnerCurve theta ∈ SU2Characters.SU2 := by
  obtain ⟨s0, hs0, hp0, hbr0, hroot0⟩ := p.exists_smooth_branch_neighborhood
  obtain ⟨u, hu, hcurve⟩ := p.canonicalPartnerCurve_contDiffAt_analytic.contDiffOn
    (m := ∞) (by simp) (by intro _; rfl)
  have htheta : Ioo (0 : ℝ) (Real.pi / 2) ∈ 𝓝 p.theta :=
    isOpen_Ioo.mem_nhds ⟨p.theta_pos, p.theta_lt_half_pi⟩
  have he : {theta | theta ∈ s0 ∧ theta ∈ u ∧ theta ∈ Ioo (0 : ℝ) (Real.pi / 2)}
      ∈ 𝓝 p.theta := by
    filter_upwards [hs0.mem_nhds hp0, hu, htheta] with theta h0 h1 h2
    exact ⟨h0, h1, h2⟩
  obtain ⟨s, hs, hso, hps⟩ := mem_nhds_iff.mp he
  refine ⟨s, hso, hps, (canonical_meridian_contDiff.of_le (by simp)).contDiffOn,
    hcurve.mono (fun theta ht => (hs ht).2.1), ?_⟩
  intro theta ht
  have hx := hs ht
  obtain ⟨hroot, hphysical⟩ := hroot0 theta hx.1
  have hq := SU2Characters.coordinate_abs_lt_one hx.2.2.1 hx.2.2.2.le
    hphysical.1 hphysical.2
  exact ⟨hroot, (SU2Characters.meridian theta).property,
    (SU2Characters.partner theta (p.branch theta) hq).property⟩

end Point
end KnotHolonomy.Family.RileyImplicitBranch






