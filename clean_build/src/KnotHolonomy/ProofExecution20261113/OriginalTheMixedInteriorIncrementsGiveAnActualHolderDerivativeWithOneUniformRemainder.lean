import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 39000000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalTheMixedInteriorIncrementsGiveAnActualHolderDerivativeWithOneUniformRemainder

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p q d A M B : ℝ}

private theorem scaled_defect
    (g : E → F)
    (hm : ∀ h k : E, ‖h‖ ≤ d → ‖k‖ ≤ d →
      ‖g (k + h) - g k - g h‖ ≤ A * ‖h‖ ^ p * ‖k‖ ^ q)
    (n : ℕ) (h k : E)
    (hh : ‖((1/2 : ℝ)^n) • h‖ ≤ d)
    (hk : ‖((1/2 : ℝ)^n) • k‖ ≤ d) :
    let D := fun v : E => ((2 : ℝ)^n) • g (((1/2 : ℝ)^n) • v)
    ‖D (k + h) - D k - D h‖ ≤
      A * ‖h‖ ^ p * ‖k‖ ^ q * ((1/2 : ℝ) ^ (p + q - 1)) ^ n := by
  let t := (1/2 : ℝ)
  have ht : 0 < t := by norm_num [t]
  have hn : 0 < t ^ n := pow_pos ht n
  have he : (2 : ℝ)^n * ((t^n)^p * (t^n)^q) = (t ^ (p + q - 1)) ^ n := by
    rw [← Real.rpow_add hn, ← Real.rpow_natCast_mul ht.le,
      mul_comm (n : ℝ), Real.rpow_mul_natCast ht.le,
      ← mul_pow, Real.rpow_sub_one ht.ne']
    congr 1
    dsimp [t]
    ring
  dsimp only
  rw [smul_add, ← smul_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (2 : ℝ)^n)]
  refine (mul_le_mul_of_nonneg_left (hm _ _ hh hk) (by positivity : 0 ≤ (2 : ℝ)^n)).trans ?_
  change (2 : ℝ)^n * (A * ‖(t^n) • h‖ ^ p * ‖(t^n) • k‖ ^ q) ≤
    A * ‖h‖ ^ p * ‖k‖ ^ q * (t ^ (p + q - 1)) ^ n
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hn,
    Real.mul_rpow hn.le (norm_nonneg h), Real.mul_rpow hn.le (norm_nonneg k), ← he]
  exact le_of_eq (by ring)

private theorem additive_limit [CompleteSpace F]
    (hp : 0 < p) (hq : 0 < q) (hs : 1 < p + q) (hd : 0 < d) (hA : 0 ≤ A)
    (g : E → F)
    (hm : ∀ h k : E, ‖h‖ ≤ d → ‖k‖ ≤ d →
      ‖g (k + h) - g k - g h‖ ≤ A * ‖h‖ ^ p * ‖k‖ ^ q) :
    ∃ L : E →+ F, ∀ h : E, ‖h‖ ≤ d →
      ‖g h - L h‖ ≤ A / (1 - (1/2 : ℝ) ^ (p + q - 1)) * ‖h‖ ^ (p + q) := by
  let t := (1/2 : ℝ)
  let r := t ^ (p + q - 1)
  have ht : 0 < t := by norm_num [t]
  have ht1 : t < 1 := by norm_num [t]
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have hr1 : r < 1 := Real.rpow_lt_one ht.le ht1 (sub_pos.mpr hs)
  let D := fun (h : E) (n : ℕ) => ((2 : ℝ)^n) • g ((t^n) • h)
  have small (h : E) : ∀ᶠ n : ℕ in atTop, ‖(t^n) • h‖ ≤ d := by
    have hz : Tendsto (fun n : ℕ => (t^n) • h) atTop (𝓝 (0 : E)) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le ht1).smul
        (tendsto_const_nhds (x := h))
    exact hz.norm.eventually (ge_mem_nhds (by simpa using hd : ‖(0 : E)‖ < d))
  have step (h : E) (n : ℕ) (hn : ‖(t^n) • h‖ ≤ d) :
      dist (D h n) (D h (n+1)) ≤ A * ‖h‖ ^ (p+q) * r^n := by
    have hhalf : ‖t • h‖ ≤ ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact mul_le_of_le_one_left (norm_nonneg h) ht1.le
    have hu : ‖(t^n) • (t • h)‖ ≤ d := by
      rw [norm_smul] at hn ⊢
      exact (mul_le_mul_of_nonneg_left hhalf (norm_nonneg _)).trans hn
    have he : t • h + t • h = h := by
      rw [← add_smul, show t + t = 1 by norm_num [t], one_smul]
    have hdef : ‖D (t • h + t • h) n - D (t • h) n - D (t • h) n‖ ≤
        A * ‖t • h‖ ^ p * ‖t • h‖ ^ q * r^n :=
      scaled_defect g hm n _ _ hu hu
    have hnext : D h (n+1) = D (t • h) n + D (t • h) n := by
      dsimp only [D]
      rw [pow_succ, pow_succ, mul_smul, mul_smul, two_smul ℝ, smul_add]
    rw [he, ← sub_add_eq_sub_sub] at hdef
    rw [dist_eq_norm, hnext]
    refine hdef.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr.le n))
    rw [mul_assoc, ← Real.rpow_add_of_nonneg (norm_nonneg _) hp.le hq.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hhalf (add_pos hp hq).le) hA
  have conv (h : E) : ∃ a : F, Tendsto (D h) atTop (𝓝 a) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (small h)
    have hc : CauchySeq (fun n => D h (n+N)) := by
      apply cauchySeq_of_le_geometric r (A * ‖h‖ ^ (p+q) * r^N) hr1
      intro n
      rw [show n + 1 + N = n + N + 1 by omega, mul_assoc _ (r^N),
        mul_comm (r^N), ← pow_add]
      exact step h _ (hN _ (Nat.le_add_left N n))
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨a, (tendsto_add_atTop_iff_nat N).mp ha⟩
  choose l hl using conv
  have ha (k h : E) : l (k+h) = l k + l h := by
    have he : ‖l (k+h) - l k - l h‖ ≤ 0 := by
      have hz : Tendsto (fun n : ℕ => A * ‖h‖ ^ p * ‖k‖ ^ q * r^n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul
          (A * ‖h‖ ^ p * ‖k‖ ^ q)
      refine le_of_tendsto_of_tendsto (((hl (k+h)).sub (hl k)).sub (hl h)).norm hz ?_
      filter_upwards [small h, small k] with n hn kn
      exact scaled_defect g hm n h k hn kn
    rw [← sub_add_eq_sub_sub] at he
    exact sub_eq_zero.mp (norm_le_zero_iff.mp he)
  let L : E →+ F := {
    toFun := l
    map_add' := ha
    map_zero' := by
      have h0 := ha 0 0
      rw [zero_add] at h0
      exact add_left_cancel (h0.symm.trans (add_zero _).symm) }
  refine ⟨L, fun h hh => ?_⟩
  have hall (n : ℕ) : ‖(t^n) • h‖ ≤ d := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos ht n)]
    exact (mul_le_of_le_one_left (norm_nonneg h) (pow_le_one₀ ht.le ht1.le)).trans hh
  have hb := dist_le_of_le_geometric_of_tendsto₀ r (A * ‖h‖ ^ (p+q))
    hr1 (fun n => step h n (hall n)) (hl h)
  rw [dist_eq_norm, show D h 0 = g h by simp [D], mul_div_right_comm] at hb
  exact hb

private theorem derivative_from_limit
    (hs : 1 < p + q) (hd : 0 < d) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (f : E → F) (x : E)
    (hf : ∀ h : E, ‖h‖ ≤ 2*d → ‖f (x+h)‖ ≤ M)
    (L : E →+ F)
    (he : ∀ h : E, ‖h‖ ≤ d → ‖f (x+h) - f x - L h‖ ≤ B * ‖h‖ ^ (p+q)) :
    HasFDerivAt f (fderiv ℝ f x) x ∧
    ‖fderiv ℝ f x‖ ≤ (2*M + B*d^(p+q))/d ∧
    ∀ h : E, ‖h‖ ≤ d → ‖f (x+h) - f x - fderiv ℝ f x h‖ ≤ B * ‖h‖ ^ (p+q) := by
  have hx : ‖f x‖ ≤ M := by simpa using hf 0 (by rw [norm_zero]; positivity)
  have bound (h : E) (hh : ‖h‖ ≤ d) : ‖L h‖ ≤ 2*M + B*d^(p+q) := by
    have hg : ‖f (x+h) - f x‖ ≤ 2*M :=
      (norm_sub_le _ _).trans (by linarith [hf h (by linarith)])
    have hr := (he h hh).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg h) hh (by linarith : 0 ≤ p+q)) hB)
    exact (show ‖L h‖ ≤ ‖f (x+h) - f x‖ + ‖f (x+h) - f x - L h‖ by
      simpa using norm_sub_le (f (x+h) - f x) (f (x+h) - f x - L h)).trans
        (add_le_add hg hr)
  have hc : Continuous L := by
    apply L.continuous_of_isBounded_nhds_zero (Metric.ball_mem_nhds 0 hd)
    refine isBounded_iff_forall_norm_le.mpr ⟨2*M + B*d^(p+q), ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    exact bound h (by simpa [Metric.mem_ball] using (Metric.mem_ball.mp hh).le)
  let T : E →L[ℝ] F := L.toRealLinearMap hc
  have hT : HasFDerivAt f T x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have hn : Tendsto (fun h : E => ‖h‖) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (α := E) (x := 𝓝 0)).norm
    have hz : Tendsto (fun h : E => B * ‖h‖ ^ (p+q-1)) (𝓝 0) (𝓝 0) := by
      simpa using (hn.rpow_const_nhds_zero (sub_pos.mpr hs)).const_mul B
    filter_upwards [hn.eventually (ge_mem_nhds hd), hz.eventually (ge_mem_nhds hε)]
      with h hh hsmall
    refine (he h hh).trans ?_
    calc
      B * ‖h‖ ^ (p+q) = B * ‖h‖ ^ (p+q-1) * ‖h‖ := by
        rw [mul_assoc]
        have hpow := Real.rpow_add_of_nonneg (norm_nonneg h) (sub_pos.mpr hs).le
          (show (0 : ℝ) ≤ 1 by norm_num)
        rw [sub_add_cancel, Real.rpow_one] at hpow
        rw [hpow]
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg h)
  rw [hT.fderiv]
  refine ⟨hT, ?_, he⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have hvd : ‖d • v‖ = d := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd, hv, mul_one]
  have hb : ‖T (d • v)‖ ≤ 2*M + B*d^(p+q) := bound _ hvd.le
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hd, mul_comm d] at hb
  exact (le_div_iff₀ hd).mpr hb

private theorem nearby_derivatives
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f : E → F) (x y : E) (hx : x ≠ y) (hd : dist x y ≤ d)
    (hm : ∀ h k : E, ‖h‖ ≤ d → ‖k‖ ≤ d →
      ‖(f ((x + k) + h) - f (x + k)) - (f (x + h) - f x)‖ ≤
        A * ‖h‖ ^ p * ‖k‖ ^ q)
    (ex : ∀ h : E, ‖h‖ ≤ d → ‖f (x+h) - f x - fderiv ℝ f x h‖ ≤ B * ‖h‖ ^ (p+q))
    (ey : ∀ h : E, ‖h‖ ≤ d → ‖f (y+h) - f y - fderiv ℝ f y h‖ ≤ B * ‖h‖ ^ (p+q)) :
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ (2*B+A) * dist x y ^ (p+q-1) := by
  let t := dist x y
  have ht : 0 < t := dist_pos.mpr hx
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let h := t • v
  have hh : ‖h‖ = t := by
    rw [show h = t • v from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hv, mul_one]
  have hk : ‖y - x‖ = t := by rw [← dist_eq_norm, dist_comm]
  have hb := hm h (y-x) (hh.le.trans hd) (hk.le.trans hd)
  rw [add_comm x (y-x), sub_add_cancel, hh, hk, mul_assoc, ← Real.rpow_add ht] at hb
  let D := fderiv ℝ f x - fderiv ℝ f y
  have he : ‖D h‖ ≤ (2*B+A) * t^(p+q) := by
    have h1 := ex h (hh.le.trans hd)
    have h2 := ey h (hh.le.trans hd)
    rw [hh] at h1 h2
    dsimp only [D]
    rw [sub_apply, ← dist_eq_norm]
    rw [← dist_eq_norm, dist_comm] at h1 hb
    rw [← dist_eq_norm] at h2
    exact (dist_triangle (fderiv ℝ f x h) (f (x+h) - f x) (fderiv ℝ f y h)).trans
      (by linarith [dist_triangle (f (x+h) - f x) (f (y+h) - f y) (fderiv ℝ f y h)])
  change ‖D (t • v)‖ ≤ _ at he
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_comm t] at he
  change ‖D v‖ ≤ (2*B+A) * t^(p+q-1)
  rw [Real.rpow_sub_one ht.ne', ← mul_div_assoc]
  exact (le_div_iff₀ ht).mpr he

end


theorem the_superlinear_mixed_increments_give_one_actual_derivative_with_a_uniform_holder_bound :
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
    ∀ (p q d M A : ℝ), 0 < p → 0 < q → 1 < p + q → 0 < d → 0 ≤ M → 0 ≤ A →
      ∃ C : ℝ, 0 < C ∧
      ∀ (U : Set E) (f : E → F),
        (∀ x ∈ U, ∀ h : E, ‖h‖ ≤ 2 * d → ‖f (x + h)‖ ≤ M) →
        (∀ x ∈ U, ∀ h k : E, ‖h‖ ≤ d → ‖k‖ ≤ d →
          ‖(f ((x + k) + h) - f (x + k)) - (f (x + h) - f x)‖ ≤
            A * ‖h‖ ^ p * ‖k‖ ^ q) →
        (∀ x ∈ U, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ C ∧
          ∀ h : E, ‖h‖ ≤ d →
            ‖f (x + h) - f x - (fderiv ℝ f x) h‖ ≤ C * ‖h‖ ^ (p + q)) ∧
        ∀ x ∈ U, ∀ y ∈ U,
          ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * dist x y ^ (p + q - 1) := by
  intro E F _ _ _ _ _ p q d M A hp hq hs hd hM hA
  let r := (1/2 : ℝ) ^ (p+q-1)
  have hr : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hs)
  let B := A / (1-r)
  have hB : 0 ≤ B := div_nonneg hA (sub_nonneg.mpr hr.le)
  let K := (2*M + B*d^(p+q))/d
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let J := 2*K / d^(p+q-1)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let C := 1 + K + (2*B+A) + J
  have hC : 0 < C := by dsimp only [C]; positivity
  have hKC : K ≤ C := by dsimp only [C]; linarith
  have hBC : B ≤ C := by dsimp only [C]; linarith
  have hNC : 2*B+A ≤ C := by dsimp only [C]; linarith
  have hJC : J ≤ C := by dsimp only [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro U f hf hm
  have point (x : E) (hx : x ∈ U) :
      HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ K ∧
      ∀ h : E, ‖h‖ ≤ d →
        ‖f (x+h) - f x - fderiv ℝ f x h‖ ≤ B * ‖h‖ ^ (p+q) := by
    let g := fun h : E => f (x+h) - f x
    have hg (h k : E) (hh : ‖h‖ ≤ d) (hk : ‖k‖ ≤ d) :
        ‖g (k+h) - g k - g h‖ ≤ A * ‖h‖ ^ p * ‖k‖ ^ q := by
      dsimp only [g]
      rw [← add_assoc, sub_sub_sub_cancel_right]
      exact hm x hx h k hh hk
    obtain ⟨L, hL⟩ := additive_limit hp hq hs hd hA g hg
    exact derivative_from_limit (p := p) (q := q) hs hd hM hB f x (hf x hx) L hL
  constructor
  · intro x hx
    obtain ⟨hx', hb, he⟩ := point x hx
    refine ⟨hx', hb.trans hKC, fun h hh => (he h hh).trans ?_⟩
    exact mul_le_mul_of_nonneg_right hBC (by positivity)
  intro x hx y hy
  by_cases heq : x = y
  · subst y
    rw [sub_self, norm_zero]
    exact mul_nonneg hC.le (Real.rpow_nonneg dist_nonneg _)
  by_cases hxy : dist x y ≤ d
  · have hnear := nearby_derivatives hA hB f x y heq hxy (hm x hx)
      (point x hx).2.2 (point y hy).2.2
    exact hnear.trans (mul_le_mul_of_nonneg_right hNC (Real.rpow_nonneg dist_nonneg _))
  have hpow := Real.rpow_le_rpow hd.le (le_of_not_ge hxy) (sub_pos.mpr hs).le
  calc
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ ‖fderiv ℝ f x‖ + ‖fderiv ℝ f y‖ := norm_sub_le _ _
    _ ≤ K + K := add_le_add (point x hx).2.1 (point y hy).2.1
    _ = J * d^(p+q-1) := by
      dsimp only [J]
      rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hd _).ne', two_mul]
    _ ≤ C * dist x y ^ (p+q-1) := mul_le_mul hJC hpow (by positivity) hC.le


end KnotHolonomy.ProofExecution20261113.OriginalTheMixedInteriorIncrementsGiveAnActualHolderDerivativeWithOneUniformRemainder
