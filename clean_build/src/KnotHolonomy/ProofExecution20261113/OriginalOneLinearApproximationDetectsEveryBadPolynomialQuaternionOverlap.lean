import KnotHolonomy.ProofExecution20261113.OriginalTheLargeConnectionCancelsInTheActualQuaternionOverlap
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

open Filter
open scoped Topology
local notation "Q" => Quaternion ℝ
open private left_one from KnotHolonomy.ProofExecution20261113.OriginalTheLargeConnectionCancelsInTheActualQuaternionOverlap

namespace KnotHolonomy.ProofExecution20261113.OriginalOneLinearApproximationDetectsEveryBadPolynomialQuaternionOverlap

universe u

private theorem common_rotation (l r y : Q) (hy : ‖y‖ = 1) :
    (r * star y) * star (l * star y) = r * star l := by
  rw [star_mul, star_star, ← mul_assoc, mul_assoc r (star y) y,
    left_one y hy, mul_one]

private theorem overlap_bound {l r : Q} (hl : ‖l‖ ≤ 2) (hr : ‖r‖ ≤ 2) :
    ‖r * star l‖ ≤ 4 := by
  rw [norm_mul, Quaternion.norm_star]
  calc
    _ ≤ (2 : ℝ) * 2 := mul_le_mul hr hl (norm_nonneg _) (by norm_num)
    _ = 4 := by norm_num

private def radii {X : Type u} (parallelSections : Submodule ℝ (X → Q)) (T : X → Q) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ ∃ P ∈ parallelSections, ∀ x, ‖T x - P x‖ ≤ r}

private theorem radii_bounded {X : Type u} (parallelSections : Submodule ℝ (X → Q)) (T : X → Q) :
    BddBelow (radii parallelSections T) :=
  ⟨0, fun _ hr => hr.1⟩

private theorem four_admissible {X : Type u} (parallelSections : Submodule ℝ (X → Q))
    (T : X → Q) (h : ∀ x, ‖T x‖ ≤ 4) : 4 ∈ radii parallelSections T := by
  refine ⟨by norm_num, 0, parallelSections.zero_mem, fun x => ?_⟩
  simpa using h x

private theorem approximate_one {X : Type u} (parallelSections : Submodule ℝ (X → Q))
    (T : X → Q) (h : ∀ x, ‖T x‖ ≤ 4) (δ : ℝ) (hδ : 0 < δ) :
    let d := sInf (radii parallelSections T)
    (0 ≤ d ∧ d ≤ 4) ∧ ∃ P ∈ parallelSections, ∀ x, ‖T x - P x‖ ≤ d + Real.sqrt δ := by
  intro d
  have h4 := four_admissible parallelSections T h
  have hn : (radii parallelSections T).Nonempty := ⟨4, h4⟩
  have h0 : 0 ≤ d := le_csInf hn (fun _ hr => hr.1)
  refine ⟨⟨h0, csInf_le (radii_bounded parallelSections T) h4⟩, ?_⟩
  have hlt : d < d + Real.sqrt δ := lt_add_of_pos_right _ (Real.sqrt_pos.2 hδ)
  obtain ⟨r, hr, hsmall⟩ := exists_lt_of_csInf_lt hn hlt
  obtain ⟨_, P, hP, he⟩ := hr
  exact ⟨P, hP, fun x => (he x).trans hsmall.le⟩

private theorem approximation_estimate {X : Type u} (T P : ℕ → X → Q)
    (d Δ : ℕ → ℝ) (hΔ : ∀ n, 0 < Δ n)
    (he : ∀ n x, ‖T n x - P n x‖ ≤ d n + Real.sqrt (Δ n))
    (c : ℝ) (hc : 0 ≤ c) (hb : ∀ n, d n ^ 2 ≤ c * Δ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, ‖T n x - P n x‖ ^ 2 ≤ C * Δ n := by
  refine ⟨2 * (c + 1), by positivity, fun n x => ?_⟩
  calc
    _ ≤ (d n + Real.sqrt (Δ n)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (he n x) _
    _ ≤ 2 * (d n ^ 2 + Real.sqrt (Δ n) ^ 2) := by
      nlinarith only [sq_nonneg (d n - Real.sqrt (Δ n))]
    _ ≤ 2 * (c * Δ n + Δ n) := by
      rw [Real.sq_sqrt (hΔ n).le]
      exact mul_le_mul_of_nonneg_left (add_le_add (hb n) le_rfl) (by norm_num)
    _ = 2 * (c + 1) * Δ n := by ring

-- A finite initial segment is harmless even when Δ has no fixed positive lower bound.
private theorem finite_control (d Δ : ℕ → ℝ) (hΔ : ∀ n, 0 < Δ n) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k < N, d k ^ 2 ≤ C * Δ k := by
  induction N with
  | zero => exact ⟨0, le_rfl, fun k h => (Nat.not_lt_zero k h).elim⟩
  | succ N ih =>
    obtain ⟨C, hc, hb⟩ := ih
    refine ⟨max C (d N ^ 2 / Δ N), hc.trans (le_max_left _ _), ?_⟩
    intro k hk
    rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with heq | hlt
    · subst k
      exact (div_le_iff₀ (hΔ N)).mp (le_max_right _ _)
    · exact (hb k hlt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hΔ k).le)

private theorem large_errors (d Δ : ℕ → ℝ) (hΔ : ∀ n, 0 < Δ n)
    (hbad : ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ n, d n ^ 2 ≤ C * Δ n) (c : ℝ) :
    ∃ᶠ k in atTop, c * Δ k < d k ^ 2 := by
  rw [frequently_atTop]
  intro N
  obtain ⟨C, hc, hb⟩ := finite_control d Δ hΔ N
  by_contra hn
  apply hbad
  refine ⟨max C c, hc.trans (le_max_left _ _), fun k => ?_⟩
  rcases lt_or_ge k N with hk | hk
  · exact (hb k hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hΔ k).le)
  · have hle : d k ^ 2 ≤ c * Δ k := le_of_not_gt (fun h => hn ⟨k, hk, h⟩)
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hΔ k).le)

private theorem small_relative_error (a δ : ℝ) (ha : 0 ≤ a) (hδ : 0 < δ)
    (n : ℕ) (h : ((n : ℝ) + 1) ^ 2 * δ < a ^ 2) :
    0 < a ∧ Real.sqrt δ / a ≤ 1 / ((n : ℝ) + 1) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hs : 0 < a ^ 2 := lt_trans (by positivity) h
  have hp : 0 < a := by
    rcases ha.eq_or_lt with h0 | hpos
    · rw [← h0] at hs
      norm_num at hs
    · exact hpos
  refine ⟨hp, (div_le_div_iff₀ hp hn).mpr ?_⟩
  rw [one_mul, mul_comm]
  apply le_of_sq_le_sq _ ha
  rw [mul_pow, Real.sq_sqrt hδ.le]
  exact h.le

private theorem extract_scales (d Δ : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n)
    (hΔ : ∀ n, 0 < Δ n)
    (hbad : ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ n, d n ^ 2 ≤ C * Δ n) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ n, 0 < d (t n)) ∧
      (∀ n, Real.sqrt (Δ (t n)) / d (t n) ≤ 1) ∧
      Tendsto (fun n => Real.sqrt (Δ (t n)) / d (t n)) atTop (𝓝 0) ∧
      Tendsto (fun n => Δ (t n) / d (t n) ^ 2) atTop (𝓝 0) := by
  have hfreq : ∀ n : ℕ, ∃ᶠ k in atTop, ((n : ℝ) + 1) ^ 2 * Δ k < d k ^ 2 :=
    fun _ => large_errors d Δ hΔ hbad _
  obtain ⟨t, ht, hlarge⟩ := extraction_forall_of_frequently hfreq
  have hscale := fun n => small_relative_error _ _ (hd (t n)) (hΔ (t n)) n (hlarge n)
  have hp : ∀ n, 0 < d (t n) := fun n => (hscale n).1
  have hsmall : Tendsto (fun n => Real.sqrt (Δ (t n)) / d (t n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat ?_ (fun n => (hscale n).2)
    exact fun n => div_nonneg (Real.sqrt_nonneg _) (hp n).le
  refine ⟨t, ht, hp, fun n => (hscale n).2.trans ?_, hsmall, ?_⟩
  · exact (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr (by
      rw [one_mul]
      exact le_add_of_nonneg_left (Nat.cast_nonneg n))
  · have hpow := hsmall.pow 2
    have hs : ∀ k, Real.sqrt (Δ k) ^ 2 = Δ k := fun k => Real.sq_sqrt (hΔ k).le
    simpa only [div_pow, hs, zero_pow (by decide : 2 ≠ 0)] using hpow

private theorem rescaled_bound (z : Q) (a δ : ℝ) (ha : 0 < a)
    (he : ‖z‖ ≤ a + Real.sqrt δ) :
    ‖a⁻¹ • z‖ ≤ 1 + Real.sqrt δ / a := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), ← div_eq_inv_mul]
  calc
    _ ≤ (a + Real.sqrt δ) / a := div_le_div_of_nonneg_right he ha.le
    _ = _ := by rw [add_div, div_self ha.ne']

private theorem undo_rescaling (z p s : Q) (a : ℝ) (ha : 0 < a) :
    ‖z - (p + a • s)‖ = a * ‖a⁻¹ • (z - p) - s‖ := by
  have h : a • (a⁻¹ • (z - p) - s) = z - (p + a • s) := by
    rw [smul_sub, smul_inv_smul₀ ha.ne', sub_add_eq_sub_sub]
  calc
    _ = ‖a • (a⁻¹ • (z - p) - s)‖ := by rw [h]
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]

-- Translation by the chosen approximant and dilation both stay in the same submodule.
private theorem separation {X : Type u} (parallelSections : Submodule ℝ (X → Q)) (T P : X → Q)
    (hP : P ∈ parallelSections) (ha : 0 < sInf (radii parallelSections T)) (S : X → Q) (hS : S ∈ parallelSections) :
    ∃ x : X, 1 / 2 ≤ ‖(sInf (radii parallelSections T))⁻¹ • (T x - P x) - S x‖ := by
  let a := sInf (radii parallelSections T)
  by_contra hn
  have hsmall : ∀ x, ‖a⁻¹ • (T x - P x) - S x‖ ≤ 1 / 2 :=
    fun x => (lt_of_not_ge (fun h => hn ⟨x, h⟩)).le
  have hp : 0 < a := ha
  have hadm : a / 2 ∈ radii parallelSections T := by
    refine ⟨by positivity, P + a • S, parallelSections.add_mem hP (parallelSections.smul_mem a hS), fun x => ?_⟩
    change ‖T x - (P x + a • S x)‖ ≤ a / 2
    rw [undo_rescaling _ _ _ _ hp]
    calc
      _ ≤ a * (1 / 2) := mul_le_mul_of_nonneg_left (hsmall x) hp.le
      _ = _ := by ring
  have hle : a ≤ a / 2 := csInf_le (radii_bounded parallelSections T) hadm
  exact (not_lt_of_ge hle) (half_lt_self hp)

private theorem normalized_bounds {X : Type u} (T P : ℕ → X → Q)
    (d Δ : ℕ → ℝ) (t : ℕ → ℕ)
    (he : ∀ n x, ‖T n x - P n x‖ ≤ d n + Real.sqrt (Δ n))
    (hp : ∀ n, 0 < d (t n))
    (hb : ∀ n, Real.sqrt (Δ (t n)) / d (t n) ≤ 1)
    (hl : Tendsto (fun n => Real.sqrt (Δ (t n)) / d (t n)) atTop (𝓝 0)) :
    let F := fun n x => (d (t n))⁻¹ • (T (t n) x - P (t n) x)
    (∀ n x, ‖F n x‖ ≤ 2) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, ‖F n x‖ ≤ 1 + ε) := by
  intro F
  have hnorm : ∀ n x, ‖F n x‖ ≤ 1 + Real.sqrt (Δ (t n)) / d (t n) :=
    fun n x => rescaled_bound _ _ _ (hp n) (he (t n) x)
  constructor
  · intro n x
    exact (hnorm n x).trans (by linarith only [hb n])
  · intro ε hε
    filter_upwards [hl.eventually (gt_mem_nhds hε)] with n hn
    intro x
    exact (hnorm n x).trans (add_le_add le_rfl (le_of_lt hn))

theorem one_linear_approximation_detects_every_bad_polynomial_quaternion_overlap :
    ∀ (X : Type u) (parallelSections : Submodule ℝ (X → Q)) (L R : ℕ → X → Q) (Δ : ℕ → ℝ),
    (∀ n, 0 < Δ n) →
    (∀ n x, ‖L n x‖ ≤ 2 ∧ ‖R n x‖ ≤ 2) →
    let T := fun n x => R n x * star (L n x)
    let d := fun n => sInf {r : ℝ | 0 ≤ r ∧ ∃ P ∈ parallelSections, ∀ x, ‖T n x - P x‖ ≤ r}
    (∀ n, 0 ≤ d n ∧ d n ≤ 4) ∧
    (∀ (n : ℕ) (x : X) (Y : Q), ‖Y‖ = 1 →
      (R n x * star Y) * star (L n x * star Y) = T n x) ∧
    ∃ P : ℕ → X → Q, (∀ n, P n ∈ parallelSections ∧ ∀ x, ‖T n x - P n x‖ ≤ d n + Real.sqrt (Δ n)) ∧
    ((∃ C : ℝ, 0 ≤ C ∧ ∀ n x, ‖T n x - P n x‖ ^ 2 ≤ C * Δ n) ∨
      ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ n, 0 < d (t n)) ∧
        Tendsto (fun n => Δ (t n) / d (t n) ^ 2) atTop (𝓝 0) ∧
        let F := fun n x => (d (t n))⁻¹ • (T (t n) x - P (t n) x)
        (∀ n x, ‖F n x‖ ≤ 2) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, ‖F n x‖ ≤ 1 + ε) ∧
        ∀ n, ∀ S ∈ parallelSections, ∃ x : X, 1 / 2 ≤ ‖F n x - S x‖) := by
  intro X parallelSections L R Δ hΔ hLR T d
  have hT : ∀ n x, ‖T n x‖ ≤ 4 :=
    fun n x => overlap_bound (hLR n x).1 (hLR n x).2
  have happ := fun n => approximate_one parallelSections (T n) (hT n) (Δ n) (hΔ n)
  have hd : ∀ n, 0 ≤ d n ∧ d n ≤ 4 := fun n => (happ n).1
  refine ⟨hd, fun n x Y hY => common_rotation (L n x) (R n x) Y hY, ?_⟩
  have hchoose : ∀ n, ∃ P ∈ parallelSections, ∀ x, ‖T n x - P x‖ ≤ d n + Real.sqrt (Δ n) :=
    fun n => (happ n).2
  choose P hP he using hchoose
  refine ⟨P, fun n => ⟨hP n, he n⟩, ?_⟩
  by_cases hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, d n ^ 2 ≤ C * Δ n
  · obtain ⟨C, hc, hbound⟩ := hb
    exact Or.inl (approximation_estimate T P d Δ hΔ he C hc hbound)
  · obtain ⟨t, ht, hp, hsmall, hlim, hratio⟩ :=
      extract_scales d Δ (fun n => (hd n).1) hΔ hb
    obtain ⟨h2, hnear⟩ := normalized_bounds T P d Δ t he hp hsmall hlim
    refine Or.inr ⟨t, ht, hp, hratio, h2, hnear, ?_⟩
    intro n S hS
    exact separation parallelSections (T (t n)) (P (t n)) (hP (t n)) (hp n) S hS

private theorem checkedExpected :
  ∀ (X : Type u) (parallelSections : Submodule ℝ (X → Q)) (L R : ℕ → X → Q) (Δ : ℕ → ℝ),
    (∀ n, 0 < Δ n) →
    (∀ n x, ‖L n x‖ ≤ 2 ∧ ‖R n x‖ ≤ 2) →
    let T := fun n x => R n x * star (L n x)
    let d := fun n => sInf {r : ℝ | 0 ≤ r ∧ ∃ P ∈ parallelSections, ∀ x, ‖T n x - P x‖ ≤ r}
    (∀ n, 0 ≤ d n ∧ d n ≤ 4) ∧
    (∀ (n : ℕ) (x : X) (Y : Q), ‖Y‖ = 1 →
      (R n x * star Y) * star (L n x * star Y) = T n x) ∧
    ∃ P : ℕ → X → Q, (∀ n, P n ∈ parallelSections ∧ ∀ x, ‖T n x - P n x‖ ≤ d n + Real.sqrt (Δ n)) ∧
    ((∃ C : ℝ, 0 ≤ C ∧ ∀ n x, ‖T n x - P n x‖ ^ 2 ≤ C * Δ n) ∨
      ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ n, 0 < d (t n)) ∧
        Tendsto (fun n => Δ (t n) / d (t n) ^ 2) atTop (𝓝 0) ∧
        let F := fun n x => (d (t n))⁻¹ • (T (t n) x - P (t n) x)
        (∀ n x, ‖F n x‖ ≤ 2) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, ‖F n x‖ ≤ 1 + ε) ∧
        ∀ n, ∀ S ∈ parallelSections, ∃ x : X, 1 / 2 ≤ ‖F n x - S x‖) := one_linear_approximation_detects_every_bad_polynomial_quaternion_overlap.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneLinearApproximationDetectsEveryBadPolynomialQuaternionOverlap
