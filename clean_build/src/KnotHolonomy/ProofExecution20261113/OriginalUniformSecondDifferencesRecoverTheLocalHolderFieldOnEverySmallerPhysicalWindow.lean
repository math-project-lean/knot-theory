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
set_option maxHeartbeats 12500000

namespace KnotHolonomy.ProofExecution20261113.OriginalUniformSecondDifferencesRecoverTheLocalHolderFieldOnEverySmallerPhysicalWindow

/-- A common coefficient is fixed before specifying a field or its domain.
The last estimate holds even beyond the radius of the outer window. -/
private theorem chooseUniformCoefficient
    (s d M A : ℝ) (hs : 0 < s) (hs' : s < 1) (hd : 0 < d)
    (hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧
      C * (2 : ℝ) ^ s + A ≤ 2 * C ∧
      ∀ r : ℝ, d ≤ r → 2 * M ≤ C * r ^ s := by
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hpow : (2 : ℝ) ^ s < 2 := by
    calc
      (2 : ℝ) ^ s < (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt htwo hs'
      _ = 2 := Real.rpow_one _
  have hgap : 0 < 2 - (2 : ℝ) ^ s := sub_pos.mpr hpow
  have hscale : 0 < d ^ s := Real.rpow_pos_of_pos hd s
  let B : ℝ := 2 * M / d ^ s
  let D : ℝ := A / (2 - (2 : ℝ) ^ s)
  have hB : 0 ≤ B :=
    div_nonneg (mul_nonneg (by norm_num) hM) hscale.le
  have hD : 0 ≤ D := div_nonneg hA hgap.le
  let C : ℝ := 1 + B + D
  have hC : 0 < C := by
    dsimp only [C]
    linarith only [hB, hD]
  have hCB : B ≤ C := by
    dsimp only [C]
    linarith only [hD]
  have hCD : D ≤ C := by
    dsimp only [C]
    linarith only [hB]
  refine ⟨C, hC, ?_, ?_⟩
  · have habsorb : A ≤ C * (2 - (2 : ℝ) ^ s) :=
      (div_le_iff₀ hgap).mp hCD
    linarith only [habsorb]
  · intro r hr
    have hbase : 2 * M ≤ C * d ^ s :=
      (div_le_iff₀ hscale).mp hCB
    have hmono : d ^ s ≤ r ^ s :=
      Real.rpow_le_rpow hd.le hr hs.le
    exact hbase.trans (mul_le_mul_of_nonneg_left hmono hC.le)

/-- Doubling is exact in both the domain and the codomain. -/
private theorem normOfDouble
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) : ‖v + v‖ = 2 * ‖v‖ := by
  calc
    ‖v + v‖ = ‖(2 : ℝ) • v‖ := by rw [two_smul]
    _ = ‖(2 : ℝ)‖ * ‖v‖ := norm_smul _ _
    _ = 2 * ‖v‖ := by rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The second difference has the sign of the later increment minus
the earlier one. Subtracting it from the total gives twice the earlier one. -/
private theorem earlierIncrement
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u v w : F) :
    2 * ‖v - u‖ ≤ ‖w - u‖ + ‖(w - v) - (v - u)‖ := by
  have hsum :
      ((w - v) - (v - u)) + ((v - u) + (v - u)) = w - u := by
    calc
      _ = (((w - v) - (v - u)) + (v - u)) + (v - u) :=
        (add_assoc _ _ _).symm
      _ = (w - v) + (v - u) := by rw [sub_add_cancel]
      _ = w - u := sub_add_sub_cancel _ _ _
  have hid :
      (v - u) + (v - u) = (w - u) - ((w - v) - (v - u)) := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact hsum
  calc
    2 * ‖v - u‖ = ‖(v - u) + (v - u)‖ := (normOfDouble _).symm
    _ = ‖(w - u) - ((w - v) - (v - u))‖ := by rw [hid]
    _ ≤ ‖w - u‖ + ‖(w - v) - (v - u)‖ := norm_sub_le _ _

/-- One descent step uses the doubled estimate only at the original center. -/
private theorem descendAtCenter
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s A C : ℝ) (habsorb : C * (2 : ℝ) ^ s + A ≤ 2 * C)
    (f : E → F) (x h : E)
    (hsecond :
      ‖(f ((x + h) + h) - f (x + h)) - (f (x + h) - f x)‖ ≤ A * ‖h‖ ^ s)
    (hdouble :
      ‖f (x + (h + h)) - f x‖ ≤ C * ‖h + h‖ ^ s) :
    ‖f (x + h) - f x‖ ≤ C * ‖h‖ ^ s := by
  have hscale :
      ‖h + h‖ ^ s = (2 : ℝ) ^ s * ‖h‖ ^ s := by
    rw [normOfDouble]
    exact Real.mul_rpow (by norm_num) (norm_nonneg h)
  have htotal :
      ‖f ((x + h) + h) - f x‖ ≤ C * ((2 : ℝ) ^ s * ‖h‖ ^ s) := by
    rw [add_assoc x h h, ← hscale]
    exact hdouble
  have hnonneg : 0 ≤ ‖h‖ ^ s :=
    Real.rpow_nonneg (norm_nonneg h) _
  have hstep :
      2 * ‖f (x + h) - f x‖ ≤ 2 * (C * ‖h‖ ^ s) := by
    calc
      2 * ‖f (x + h) - f x‖ ≤
          ‖f ((x + h) + h) - f x‖ +
            ‖(f ((x + h) + h) - f (x + h)) - (f (x + h) - f x)‖ :=
        earlierIncrement (f x) (f (x + h)) (f ((x + h) + h))
      _ ≤ C * ((2 : ℝ) ^ s * ‖h‖ ^ s) + A * ‖h‖ ^ s :=
        add_le_add htotal hsecond
      _ = (C * (2 : ℝ) ^ s + A) * ‖h‖ ^ s := by
        rw [add_mul, mul_assoc]
      _ ≤ (2 * C) * ‖h‖ ^ s :=
        mul_le_mul_of_nonneg_right habsorb hnonneg
      _ = 2 * (C * ‖h‖ ^ s) := mul_assoc _ _ _
  linarith only [hstep]

/-- The natural number only bounds the number of doublings needed.
Stop as soon as the radius exceeds d, so the size hypothesis is only
used inside the prescribed outer window. -/
private theorem finiteDescent
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s d M A C : ℝ)
    (habsorb : C * (2 : ℝ) ^ s + A ≤ 2 * C)
    (hlarge : ∀ r : ℝ, d ≤ r → 2 * M ≤ C * r ^ s)
    (f : E → F) (x : E)
    (hx : ‖f x‖ ≤ M)
    (hsize : ∀ h : E, ‖h‖ ≤ 2 * d → ‖f (x + h)‖ ≤ M)
    (hsecond : ∀ h : E, ‖h‖ ≤ d →
      ‖(f ((x + h) + h) - f (x + h)) - (f (x + h) - f x)‖ ≤ A * ‖h‖ ^ s)
    (k : ℕ) :
    ∀ h : E, ‖h‖ ≤ 2 * d → d < (2 : ℝ) ^ k * ‖h‖ →
      ‖f (x + h) - f x‖ ≤ C * ‖h‖ ^ s := by
  have hstop :
      ∀ h : E, ‖h‖ ≤ 2 * d → d < ‖h‖ →
        ‖f (x + h) - f x‖ ≤ C * ‖h‖ ^ s := by
    intro h houter hfar
    calc
      ‖f (x + h) - f x‖ ≤ ‖f (x + h)‖ + ‖f x‖ :=
        norm_sub_le _ _
      _ ≤ M + M := add_le_add (hsize h houter) hx
      _ = 2 * M := (two_mul M).symm
      _ ≤ C * ‖h‖ ^ s := hlarge _ hfar.le
  induction k with
  | zero =>
      intro h houter hexit
      rw [pow_zero, one_mul] at hexit
      exact hstop h houter hexit
  | succ k ih =>
      intro h houter hexit
      rcases le_or_gt ‖h‖ d with hsmall | hfar
      · have hnext : ‖h + h‖ ≤ 2 * d := by
          rw [normOfDouble]
          exact mul_le_mul_of_nonneg_left hsmall (by norm_num)
        have hexit' : d < (2 : ℝ) ^ k * ‖h + h‖ := by
          calc
            d < (2 : ℝ) ^ (k + 1) * ‖h‖ := hexit
            _ = (2 : ℝ) ^ k * (2 * ‖h‖) := by
              rw [pow_succ, mul_assoc]
            _ = (2 : ℝ) ^ k * ‖h + h‖ := by rw [normOfDouble]
        have hdouble := ih (h + h) hnext hexit'
        exact descendAtCenter s A C habsorb f x h
          (hsecond h hsmall) hdouble
      · exact hstop h houter hfar

theorem uniform_second_differences_below_order_one_control_the_same_first_differences_on_all_inner_points :
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F],
    ∀ (s d M A : ℝ), 0 < s → s < 1 → 0 < d → 0 ≤ M → 0 ≤ A →
      ∃ C : ℝ, 0 < C ∧
      ∀ (U : Set E) (f : E → F),
        (∀ x ∈ U, ∀ h : E, ‖h‖ ≤ 2 * d → ‖f (x + h)‖ ≤ M) →
        (∀ x ∈ U, ∀ h : E, ‖h‖ ≤ d →
          ‖(f ((x + h) + h) - f (x + h)) - (f (x + h) - f x)‖ ≤ A * ‖h‖ ^ s) →
        (∀ x ∈ U, ∀ h : E, ‖h‖ ≤ 2 * d → ‖f (x + h) - f x‖ ≤ C * ‖h‖ ^ s) ∧
        ∀ x ∈ U, ∀ y ∈ U, ‖f x - f y‖ ≤ C * dist x y ^ s := by
  intro E F _ _ _ _ s d M A hs hs' hd hM hA
  obtain ⟨C, hC, habsorb, hlarge⟩ :=
    chooseUniformCoefficient s d M A hs hs' hd hM hA
  refine ⟨C, hC, ?_⟩
  intro U f hsize hsecond
  have hcenter : ∀ x ∈ U, ‖f x‖ ≤ M := by
    intro x hx
    have hzero : ‖(0 : E)‖ ≤ 2 * d := by
      rw [norm_zero]
      exact mul_nonneg (by norm_num) hd.le
    simpa only [add_zero] using hsize x hx 0 hzero
  have hlocal :
      ∀ x ∈ U, ∀ h : E, ‖h‖ ≤ 2 * d →
        ‖f (x + h) - f x‖ ≤ C * ‖h‖ ^ s := by
    intro x hx h houter
    by_cases hz : h = 0
    · subst h
      rw [add_zero, sub_self, norm_zero, norm_zero]
      exact mul_nonneg hC.le (Real.rpow_nonneg le_rfl _)
    · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hz
      obtain ⟨k, hk⟩ :=
        pow_unbounded_of_one_lt (d / ‖h‖) (by norm_num : (1 : ℝ) < 2)
      have hexit : d < (2 : ℝ) ^ k * ‖h‖ :=
        (div_lt_iff₀ hpos).mp hk
      exact finiteDescent s d M A C habsorb hlarge f x
        (hcenter x hx) (hsize x hx) (hsecond x hx) k h houter hexit
  refine ⟨hlocal, ?_⟩
  intro x hx y hy
  rcases le_or_gt (dist x y) (2 * d) with hnear | hfar
  · have houter : ‖x - y‖ ≤ 2 * d := by
      rw [← dist_eq_norm]
      exact hnear
    have hxy := hlocal y hy (x - y) houter
    rw [add_comm y (x - y), sub_add_cancel] at hxy
    rw [dist_eq_norm]
    exact hxy
  · have hdxy : d ≤ dist x y := by
      linarith only [hd, hfar]
    calc
      ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hcenter x hx) (hcenter y hy)
      _ = 2 * M := (two_mul M).symm
      _ ≤ C * dist x y ^ s := hlarge _ hdxy

end KnotHolonomy.ProofExecution20261113.OriginalUniformSecondDifferencesRecoverTheLocalHolderFieldOnEverySmallerPhysicalWindow
