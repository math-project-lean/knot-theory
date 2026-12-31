import KnotHolonomy.RileyMonotonicity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Separation.Basic

namespace KnotHolonomy
open Set

@[fun_prop] theorem chebyshevS_continuous (n : ℤ) : Continuous (chebyshevS n) :=
  continuous_iff_continuousAt.mpr (fun z => (chebyshevS_hasDerivAt n z).continuousAt)

@[fun_prop] theorem rileyTau_continuous (m : ℤ) (X : ℝ) : Continuous (rileyTau m X) := by
  unfold rileyTau
  fun_prop

@[fun_prop] theorem rileyF_continuous (m : ℤ) (X : ℝ) : Continuous (rileyF m X) := by
  unfold rileyF rileyMu
  fun_prop

/-- The small angle gives a positive width below the uniform Chebyshev threshold,
and places its lower endpoint above the largest root. -/
theorem riley_small_angle_bounds (m : ℕ) (hm : 2 ≤ m) {θ : ℝ}
    (hθ : 0 < θ) (hθhi : θ ≤ 1 / (m : ℝ)) :
    0 < 4 - 4 * Real.cos θ ^ 2 ∧
    (m : ℝ) ^ 2 * (4 - 4 * Real.cos θ ^ 2) < 4 ∧
    2 * Real.cos (Real.pi / (m : ℝ)) < 4 * Real.cos θ ^ 2 - 2 := by
  have hm₂ : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hmθ : (m : ℝ) * θ ≤ 1 := by
    nlinarith only [(le_div_iff₀ hmpos).mp hθhi]
  have hθhalf : θ ≤ 1 / 2 := by nlinarith [mul_le_mul_of_nonneg_right hm₂ hθ.le]
  have hθpi : θ < Real.pi := by linarith [Real.two_le_pi]
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθpi
  have hsinm : (m : ℝ) * Real.sin θ < 1 :=
    (mul_lt_mul_of_pos_left (Real.sin_lt hθ) hmpos).trans_le hmθ
  have hid := Real.sin_sq_add_cos_sq θ
  have hd : 4 - 4 * Real.cos θ ^ 2 = 4 * Real.sin θ ^ 2 := by nlinarith only [hid]
  refine ⟨by rw [hd]; positivity, ?_, ?_⟩
  · rw [hd]
    nlinarith [sq_nonneg ((m : ℝ) * Real.sin θ - 1), mul_pos hmpos hsin]
  · have ha : Real.pi / (m : ℝ) ≤ Real.pi := by
      apply (div_le_iff₀ hmpos).2
      nlinarith [Real.pi_pos]
    have hang : 2 * θ < Real.pi / (m : ℝ) := by
      apply (lt_div_iff₀ hmpos).2
      nlinarith [Real.pi_gt_three]
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ 2 * θ) ha hang
    rw [Real.cos_two_mul] at hc
    nlinarith only [hc]

/-- At width d with m²d<4, the trace map preserves the physical strip. -/
theorem rileyTau_mem_physical_of_bound (m : ℕ) {X y : ℝ}
    (hd : 0 < 4 - X) (hsmall : (m : ℝ)^2 * (4-X) < 4)
    (hy : y ∈ Ioo (X - 2) 2) (hS : |chebyshevS ((m : ℤ)-1) y| ≤ (m : ℝ))
    (hSpos : 0 < chebyshevS ((m : ℤ)-1) y) :
    rileyTau (m : ℤ) X y ∈ Ioo (X - 2) 2 := by
  have ha : 0 < 2-y := by linarith [hy.2]
  have hb : 0 < y+2-X := by linarith [hy.1]
  have hab : 0 < (2-y)*(y+2-X) := mul_pos ha hb
  have hsquare : chebyshevS ((m : ℤ)-1) y ^ 2 ≤ (m : ℝ)^2 := by
    nlinarith [abs_le.mp hS |>.1, abs_le.mp hS |>.2]
  have hfour : 4*((2-y)*(y+2-X)) ≤ (4-X)^2 := by
    nlinarith [sq_nonneg ((2-y)-(y+2-X))]
  have hprod := mul_le_mul_of_nonneg_left hsquare (mul_nonneg (by norm_num : (0:ℝ)≤4) hab.le)
  have hprod₂ := mul_le_mul_of_nonneg_right hfour (sq_nonneg (m : ℝ))
  have hstrict := mul_lt_mul_of_pos_right hsmall hd
  have hwt : (2-y)*(y+2-X)*chebyshevS ((m : ℤ)-1) y^2 < 4-X := by
    nlinarith only [hprod, hprod₂, hstrict]
  have hwpos := mul_pos hab (sq_pos_of_pos hSpos)
  dsimp [rileyTau]
  constructor <;> nlinarith only [hwt, hwpos]

/-- All physical points, before imposing F=0, have y and tau in the same chamber. -/
theorem riley_physical_in_chamber (m : ℕ) (hm : 2 ≤ m) {θ y : ℝ}
    (hθ : 0 < θ) (hθhi : θ ≤ 1 / (m : ℝ))
    (hy : y ∈ Ioo (4 * Real.cos θ ^ 2 - 2) 2) :
    y ∈ Ioo (2 * Real.cos (Real.pi / (m : ℝ))) 2 ∧
    rileyTau (m : ℤ) (4 * Real.cos θ ^ 2) y ∈
      Ioo (2 * Real.cos (Real.pi / (m : ℝ))) 2 := by
  obtain ⟨hd, hsmall, hlo⟩ := riley_small_angle_bounds m hm hθ hθhi
  have hyc : y ∈ Ioo (2 * Real.cos (Real.pi / (m : ℝ))) 2 := ⟨hlo.trans hy.1, hy.2⟩
  have hSpos : 0 < chebyshevS ((m : ℤ)-1) y :=
    chebyshevS_pos_of_index_lt (m := (m : ℤ)) (by omega) (by omega) (by omega)
      (by simpa using hyc.1) hy.2
  have hS : |chebyshevS ((m : ℤ)-1) y| ≤ (m : ℝ) := by
    apply abs_chebyshevS_pred_le (by omega)
    · nlinarith [sq_nonneg (Real.cos θ), hy.1]
    · exact hy.2.le
  have ht := rileyTau_mem_physical_of_bound m hd hsmall hy hS hSpos
  exact ⟨hyc, ⟨hlo.trans ht.1, ht.2⟩⟩

/-- Reduction of every physical full Riley root to the diagonal equation. -/
theorem rileyF_eq_zero_iff_diagonal (m : ℕ) (hm : 2 ≤ m) {θ y : ℝ}
    (hθ : 0 < θ) (hθhi : θ ≤ 1 / (m : ℝ))
    (hy : y ∈ Ioo (4 * Real.cos θ ^ 2 - 2) 2) :
    rileyF (m : ℤ) (4 * Real.cos θ ^ 2) y = 0 ↔
      (y + 2 - 4 * Real.cos θ ^ 2) * chebyshevS ((m : ℤ)-1) y^2 = 1 := by
  constructor
  · intro hF
    obtain ⟨hyc, htc⟩ := riley_physical_in_chamber m hm hθ hθhi hy
    have hs (z : ℝ) (hz : z ∈ Ioo (2*Real.cos (Real.pi/(m:ℝ))) 2) :
        chebyshevS ((m : ℤ)-1) z ≠ 0 := by
      apply ne_of_gt
      exact chebyshevS_pos_of_index_lt (m := (m : ℤ)) (by omega) (by omega) (by omega)
        (by simpa using hz.1) hz.2
    have heq := (rileyF_eq_zero_iff_H_eq (m : ℤ) _ _ hyc.2.ne (hs y hyc)
      htc.2.ne (hs _ htc)).mp hF
    have ht := (rileyH_strictAntiOn_above_largestRoot m hm).injOn htc hyc heq
    exact (rileyTau_eq_iff_diagonal (m : ℤ) _ _ hyc.2.ne).mp ht
  · exact rileyF_eq_zero_of_diagonal (m : ℤ) _ _



theorem rileyDiagonal_strictMonoOn_physical (m : ℕ) (hm : 2 ≤ m) {θ : ℝ}
    (hθ : 0 < θ) (hθhi : θ ≤ 1 / (m : ℝ)) :
    StrictMonoOn (fun y => (y+2-4*Real.cos θ^2)*chebyshevS ((m:ℤ)-1) y^2)
      (Ioo (4*Real.cos θ^2-2) 2) := by
  intro x hx y hy hxy
  have hxc := (riley_physical_in_chamber m hm hθ hθhi hx).1
  have hyc := (riley_physical_in_chamber m hm hθ hθhi hy).1
  have hsx : 0 < chebyshevS ((m:ℤ)-1) x :=
    chebyshevS_pos_of_index_lt (m := (m : ℤ)) (by omega) (by omega) (by omega)
      (by simpa using hxc.1) hxc.2
  have hsy : 0 < chebyshevS ((m:ℤ)-1) y :=
    chebyshevS_pos_of_index_lt (m := (m : ℤ)) (by omega) (by omega) (by omega)
      (by simpa using hyc.1) hyc.2
  have hSlt := chebyshevS_strictMonoOn_above_largestRoot m hm
    ⟨hxc.1, hxc.2.le⟩ ⟨hyc.1, hyc.2.le⟩ hxy
  have hsq : chebyshevS ((m:ℤ)-1) x^2 ≤ chebyshevS ((m:ℤ)-1) y^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hSlt.le) (add_nonneg hsx.le hsy.le)]
  calc
    _ < (y+2-4*Real.cos θ^2)*chebyshevS ((m:ℤ)-1) x^2 :=
      mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hsx)
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by linarith [hy.1])

/-- Birth is exactly the change of sign of the upper endpoint. -/
theorem rileyF_upper_neg_of_birth_lt (m : ℕ) (hm : 2 ≤ m) {θ : ℝ}
    (hbirth : Real.arcsin (1/(2*(m:ℝ))) < θ) (hθhi : θ ≤ 1/(m:ℝ)) :
    0 < θ ∧ rileyF (m:ℤ) (4*Real.cos θ^2) 2 < 0 := by
  have hm₂ : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hmp : (0:ℝ) < (m:ℝ) := by linarith
  have hxpos : (0:ℝ) < 1/(2*(m:ℝ)) := by positivity
  have hxle : 1/(2*(m:ℝ)) ≤ (1:ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hθ : 0 < θ := (Real.arcsin_pos.mpr hxpos).trans hbirth
  have hmθ := (le_div_iff₀ hmp).mp hθhi
  have hθhalf : θ ≤ (1:ℝ)/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hm₂ hθ.le]
  have hθrange : θ ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> linarith [Real.pi_gt_three]
  have hsin : 1/(2*(m:ℝ)) < Real.sin θ :=
    (Real.arcsin_lt_iff_lt_sin ⟨by linarith, hxle⟩ hθrange).mp hbirth
  have hmsin := (div_lt_iff₀ (by positivity : 0 < 2*(m:ℝ))).mp hsin
  refine ⟨hθ, ?_⟩
  rw [rileyF_upper_boundary]
  push_cast
  have hid := Real.sin_sq_add_cos_sq θ
  nlinarith [sq_nonneg (2*(m:ℝ)*Real.sin θ-1)]

/-- For every m>=2, the full physical Riley equation has exactly one root
throughout the stated open-birth small-angle chamber. -/
theorem riley_existsUnique_physical_root (m : ℕ) (hm : 2 ≤ m) {θ : ℝ}
    (hbirth : Real.arcsin (1/(2*(m:ℝ))) < θ) (hθhi : θ ≤ 1/(m:ℝ)) :
    ∃! y : ℝ, y ∈ Ioo (4*Real.cos θ^2-2) 2 ∧
      rileyF (m:ℤ) (4*Real.cos θ^2) y = 0 := by
  obtain ⟨hθ, hupper⟩ := rileyF_upper_neg_of_birth_lt m hm hbirth hθhi
  have hd := (riley_small_angle_bounds m hm hθ hθhi).1
  have hends : 4*Real.cos θ^2-2 ≤ 2 := by linarith
  have hz : (0:ℝ) ∈ Icc (rileyF (m:ℤ) (4*Real.cos θ^2) 2)
      (rileyF (m:ℤ) (4*Real.cos θ^2) (4*Real.cos θ^2-2)) := by
    constructor
    · exact hupper.le
    · simp
  obtain ⟨y, hy, hF⟩ := intermediate_value_Icc' hends
    (rileyF_continuous (m:ℤ) (4*Real.cos θ^2)).continuousOn hz
  have hyopen : y ∈ Ioo (4*Real.cos θ^2-2) 2 := by
    constructor
    · apply lt_of_le_of_ne hy.1
      intro h
      subst y
      simpa using hF
    · apply lt_of_le_of_ne hy.2
      intro h
      rw [h] at hF
      linarith
  refine ⟨y, ⟨hyopen, hF⟩, ?_⟩
  intro z hz
  apply (rileyDiagonal_strictMonoOn_physical m hm hθ hθhi).injOn hz.1 hyopen
  dsimp only
  rw [(rileyF_eq_zero_iff_diagonal m hm hθ hθhi hz.1).mp hz.2,
    (rileyF_eq_zero_iff_diagonal m hm hθ hθhi hyopen).mp hF]




open Polynomial Filter
open scoped Topology

/-- Direct polynomial differentiation, valid without a chamber or diagonal hypothesis. -/
theorem rileyTau_hasDerivAt (m : ℤ) (X y : ℝ) :
    HasDerivAt (rileyTau m X)
      ((y + 2 - X) * chebyshevS (m - 1) y ^ 2 +
        (y - 2) * (chebyshevS (m - 1) y ^ 2 +
          2 * (y + 2 - X) * chebyshevS (m - 1) y *
            (Chebyshev.S ℝ (m - 1)).derivative.eval y)) y := by
  have hs := chebyshevS_hasDerivAt (m - 1) y
  have ht := ((((hasDerivAt_id y).sub_const 2).mul
    (((hasDerivAt_id y).add_const 2).sub_const X)).mul (hs.pow 2)).const_add 2
  convert ht using 1
  · funext z
    rfl
  · simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, pow_one,
      mul_one, one_mul, id_eq]
    ring

/-- Local simple-root criterion. No global control of tau is needed: continuity
    preserves the four denominator conditions in a neighborhood of the diagonal. -/
theorem rileyF_deriv_neg_diagonal_of_S_data (n : ℕ) (X y : ℝ)
    (hy : y < 2) (hb : 0 < y + 2 - X)
    (hS : 0 < chebyshevS (n : ℤ) y)
    (hSder : 0 ≤ (Chebyshev.S ℝ (n : ℤ)).derivative.eval y)
    (hdiag : (y + 2 - X) * chebyshevS (n : ℤ) y ^ 2 = 1) :
    deriv (rileyF ((n : ℤ) + 1) X) y < 0 := by
  let T : ℝ → ℝ := rileyTau ((n : ℤ) + 1) X
  let H : ℝ → ℝ := rileyH ((n : ℤ) + 1)
  let t : ℝ := 1 + (y - 2) * (chebyshevS (n : ℤ) y ^ 2 +
    2 * (y + 2 - X) * chebyshevS (n : ℤ) y *
      (Chebyshev.S ℝ (n : ℤ)).derivative.eval y)
  let q : ℝ := -(chebyshevWronskian n).eval y /
    ((y - 2) * chebyshevS (n : ℤ) y) ^ 2
  have hTy : T y = y := by
    apply rileyTau_eq_of_diagonal
    simpa only [add_sub_cancel_right] using hdiag
  have hsD := chebyshevS_hasDerivAt (n : ℤ) y
  have htD : HasDerivAt T t y := by
    simpa only [T, t, add_sub_cancel_right, hdiag] using
      rileyTau_hasDerivAt ((n : ℤ) + 1) X y
  have hden : (y - 2) * chebyshevS (n : ℤ) y ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (ne_of_lt hy)) (ne_of_gt hS)
  have hHD : HasDerivAt H q y := rileyH_hasDerivAt n y hden
  have hq : q < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (chebyshevWronskian_pos n y))
      (sq_pos_of_ne_zero hden)
  have hST_D : HasDerivAt (fun z => chebyshevS (n : ℤ) (T z))
      ((Chebyshev.S ℝ (n : ℤ)).derivative.eval y * t) y := by
    have hsT : HasDerivAt (chebyshevS (n : ℤ))
        ((Chebyshev.S ℝ (n : ℤ)).derivative.eval y) (T y) := by
      simpa only [hTy] using hsD
    convert! hsT.comp y htD using 1
  have hHT_D : HasDerivAt (fun z => H (T z)) (q * t) y := by
    have hHT : HasDerivAt H q (T y) := by simpa only [hTy] using hHD
    convert! hHT.comp y htD using 1
  let L : ℝ → ℝ := fun z => chebyshevS (n : ℤ) (T z) * (T z - 2) *
    (H (T z) - H z)
  have hLD : HasDerivAt L
      (chebyshevS (n : ℤ) y * (y - 2) * (q * t - q)) y := by
    have hd := (hST_D.mul (htD.sub_const 2)).mul (hHT_D.sub hHD)
    convert! hd using 1 <;>
      simp only [L, Pi.mul_apply, Pi.sub_apply, hTy, sub_self, mul_zero, zero_add]
  have hyNear : ∀ᶠ z in 𝓝 y, z ≠ 2 := eventually_ne_nhds (ne_of_lt hy)
  have hSNear : ∀ᶠ z in 𝓝 y, chebyshevS (n : ℤ) z ≠ 0 :=
    hsD.continuousAt.eventually_ne (ne_of_gt hS)
  have hTNear : ∀ᶠ z in 𝓝 y, T z ≠ 2 :=
    htD.continuousAt.eventually_ne (by rw [hTy]; exact ne_of_lt hy)
  have hSTNear : ∀ᶠ z in 𝓝 y, chebyshevS (n : ℤ) (T z) ≠ 0 :=
    hST_D.continuousAt.eventually_ne (by rw [hTy]; exact ne_of_gt hS)
  have hfact : rileyF ((n : ℤ) + 1) X =ᶠ[𝓝 y] L := by
    filter_upwards [hyNear, hSNear, hTNear, hSTNear] with z hz hsz htz hstz
    simpa only [L, T, H, add_sub_cancel_right] using
      (rileyF_factorization ((n : ℤ) + 1) X z hz
        (by simpa only [add_sub_cancel_right] using hsz) htz
        (by simpa only [add_sub_cancel_right] using hstz))
  have hFD := hLD.congr_of_eventuallyEq hfact
  rw [hFD.deriv]
  have hsquare : 0 < chebyshevS (n : ℤ) y ^ 2 :=
    sq_pos_of_ne_zero (ne_of_gt hS)
  have hterm : 0 ≤ 2 * (y + 2 - X) * chebyshevS (n : ℤ) y *
      (Chebyshev.S ℝ (n : ℤ)).derivative.eval y := by positivity
  have htlt : t - 1 < 0 := by
    have hp := mul_neg_of_neg_of_pos (sub_neg.mpr hy)
      (add_pos_of_pos_of_nonneg hsquare hterm)
    dsimp [t]
    nlinarith only [hp]
  have hdiff : 0 < q * t - q := by
    have hp := mul_pos_of_neg_of_neg hq htlt
    nlinarith only [hp]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hS (sub_neg.mpr hy)) hdiff

/-- In the physical chamber, every diagonal solution is a strictly decreasing
    simple zero of the full Riley polynomial, for every m >= 2. -/
theorem rileyF_deriv_neg_at_diagonal (m : ℕ) (hm : 2 ≤ m) (X y : ℝ)
    (hyl : 2 * Real.cos (Real.pi / (m : ℝ)) < y) (hyr : y < 2)
    (hb : 0 < y + 2 - X)
    (hdiag : (y + 2 - X) * chebyshevS ((m : ℤ) - 1) y ^ 2 = 1) :
    deriv (rileyF (m : ℤ) X) y < 0 := by
  have hS : 0 < chebyshevS ((m : ℤ) - 1) y :=
    chebyshevS_pos_of_index_lt (m := (m : ℤ)) (by omega) (by omega) (by omega)
      (by simpa only [Int.cast_natCast] using hyl) hyr
  have hSder := (chebyshevS_deriv_pos_above_largestRoot m hm hyl hyr.le).le
  rw [(chebyshevS_hasDerivAt ((m : ℤ) - 1) y).deriv] at hSder
  have hn : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have hm' : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
  have hcore := rileyF_deriv_neg_diagonal_of_S_data (m - 1) X y hyr hb
    (by simpa only [hn] using hS) (by simpa only [hn] using hSder)
    (by simpa only [hn] using hdiag)
  simpa only [hm'] using hcore

/-- The value and derivative conclusions together make the simple-root claim explicit. -/
theorem rileyF_simple_root_at_diagonal (m : ℕ) (hm : 2 ≤ m) (X y : ℝ)
    (hyl : 2 * Real.cos (Real.pi / (m : ℝ)) < y) (hyr : y < 2)
    (hb : 0 < y + 2 - X)
    (hdiag : (y + 2 - X) * chebyshevS ((m : ℤ) - 1) y ^ 2 = 1) :
    rileyF (m : ℤ) X y = 0 ∧ deriv (rileyF (m : ℤ) X) y < 0 :=
  ⟨rileyF_eq_zero_of_diagonal (m : ℤ) X y hdiag,
    rileyF_deriv_neg_at_diagonal m hm X y hyl hyr hb hdiag⟩





/-- Every full Riley root in the small physical chamber is a simple root. -/
theorem rileyF_deriv_neg_at_physical_root (m : ℕ) (hm : 2 ≤ m) {θ y : ℝ}
    (hθ : 0 < θ) (hθhi : θ ≤ 1 / (m : ℝ))
    (hy : y ∈ Ioo (4 * Real.cos θ ^ 2 - 2) 2)
    (hroot : rileyF (m : ℤ) (4 * Real.cos θ ^ 2) y = 0) :
    deriv (rileyF (m : ℤ) (4 * Real.cos θ ^ 2)) y < 0 := by
  have hyc := (riley_physical_in_chamber m hm hθ hθhi hy).1
  apply rileyF_deriv_neg_at_diagonal m hm _ _ hyc.1 hyc.2
  · linarith [hy.1]
  · exact (rileyF_eq_zero_iff_diagonal m hm hθ hθhi hy).mp hroot

/-- In particular, the derivative of the full polynomial is nonzero. -/
theorem rileyF_deriv_ne_zero_at_physical_root (m : ℕ) (hm : 2 ≤ m) {θ y : ℝ}
    (hθ : 0 < θ) (hθhi : θ ≤ 1 / (m : ℝ))
    (hy : y ∈ Ioo (4 * Real.cos θ ^ 2 - 2) 2)
    (hroot : rileyF (m : ℤ) (4 * Real.cos θ ^ 2) y = 0) :
    deriv (rileyF (m : ℤ) (4 * Real.cos θ ^ 2)) y ≠ 0 :=
  ne_of_lt (rileyF_deriv_neg_at_physical_root m hm hθ hθhi hy hroot)

end KnotHolonomy

