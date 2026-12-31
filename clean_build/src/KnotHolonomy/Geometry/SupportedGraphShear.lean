import KnotHolonomy.Geometry.CompactBoundaryStripGraph
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Actual supported graph shears

Raw ambient coordinates are (y,r,w), with the existing product/Pi norms.
Local graph smoothness and axis values generate all cutoffs and small widths.
Global inverse maps are obtained from genuine fiber IVT and the joint IFT.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
namespace KnotHolonomy.Geometry.SupportedGraphShear

abbrev Plane : Type := CompactBoundaryStripGraph.Plane
abbrev Space : Type := SupportedNormalTubeRotation.Space
abbrev Joint : Type := ℝ × Space

/-- Literal graph in the frozen raw ambient coordinates. -/
def graphPoint (h : Plane → ℝ) (q : Plane) : Space := ![q.1, q.2, h q]

/-- A closed rectangular support container; no round-radius preservation is claimed. -/
def box (yL yR R W : ℝ) : Set Space :=
  {p | p 0 ∈ Icc yL yR ∧ |p 1| ≤ R ∧ |p 2| ≤ W}

def fiber (H : Plane → ℝ) (ηw : ℝ → ℝ) (t : ℝ) (q : Plane) (w : ℝ) : ℝ :=
  w - Real.smoothTransition t * H q * ηw w

def shear (H : Plane → ℝ) (ηw : ℝ → ℝ) (t : ℝ) (p : Space) : Space :=
  ![p 0, p 1, fiber H ηw t (p 0, p 1) (p 2)]

@[simp] theorem shear_y (H : Plane → ℝ) (ηw : ℝ → ℝ) (t : ℝ) (p : Space) :
    shear H ηw t p 0 = p 0 := rfl
@[simp] theorem shear_r (H : Plane → ℝ) (ηw : ℝ → ℝ) (t : ℝ) (p : Space) :
    shear H ηw t p 1 = p 1 := rfl
@[simp] theorem shear_w (H : Plane → ℝ) (ηw : ℝ → ℝ) (t : ℝ) (p : Space) :
    shear H ηw t p 2 = fiber H ηw t (p 0, p 1) (p 2) := rfl

@[simp] theorem shear_zero (H : Plane → ℝ) (ηw : ℝ → ℝ) (p : Space) :
    shear H ηw 0 p = p := by
  ext i
  fin_cases i <;> simp [shear, fiber]

/-- Actual global joint regularity, requiring global regularity only of the constructed height. -/
theorem shear_joint_smooth (H : Plane → ℝ) (ηw : ℝ → ℝ)
    (hH : ContDiff ℝ ∞ H) (hηw : ContDiff ℝ ∞ ηw) :
    ContDiff ℝ ∞ (fun q : Joint => shear H ηw q.1 q.2) := by
  have h0 : ContDiff ℝ ∞ (fun q : Joint => q.2 0) :=
    (SupportedNormalTubeRotation.coordinate 0).contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ (fun q : Joint => q.2 1) :=
    (SupportedNormalTubeRotation.coordinate 1).contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ (fun q : Joint => q.2 2) :=
    (SupportedNormalTubeRotation.coordinate 2).contDiff.comp contDiff_snd
  have ha : ContDiff ℝ ∞ (fun q : Joint => Real.smoothTransition q.1) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hh := hH.comp (h0.prodMk h1)
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2.sub ((ha.mul hh).mul (hηw.comp h2))

private def axialCutoff (yL l r yR : ℝ) (y : ℝ) : ℝ :=
  Real.smoothTransition ((y-yL)/(l-yL)) *
    Real.smoothTransition ((yR-y)/(yR-r))

private theorem axialCutoff_smooth (yL l r yR : ℝ) :
    ContDiff ℝ ∞ (axialCutoff yL l r yR) := by
  unfold axialCutoff
  fun_prop

private theorem axialCutoff_bounds (yL l r yR y : ℝ) :
    0 ≤ axialCutoff yL l r yR y ∧ axialCutoff yL l r yR y ≤ 1 := by
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

private theorem axialCutoff_one (yL l r yR : ℝ) (hL : yL < l) (hR : r < yR)
    (y : ℝ) (hy : y ∈ Icc l r) : axialCutoff yL l r yR y = 1 := by
  have h1 : 1 ≤ (y-yL)/(l-yL) := (le_div_iff₀ (sub_pos.mpr hL)).mpr (by linarith [hy.1])
  have h2 : 1 ≤ (yR-y)/(yR-r) := (le_div_iff₀ (sub_pos.mpr hR)).mpr (by linarith [hy.2])
  simp [axialCutoff, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2]

private theorem axialCutoff_zero_off (yL l r yR : ℝ) (hL : yL < l) (hR : r < yR)
    (y : ℝ) (hy : y ∉ Icc yL yR) : axialCutoff yL l r yR y = 0 := by
  rcases lt_or_ge y yL with h | h
  · have hn : (y-yL)/(l-yL) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hL.le)
    simp [axialCutoff, Real.smoothTransition.zero_of_nonpos hn]
  · have hr : yR < y := lt_of_not_ge (fun he => hy ⟨h, he⟩)
    have hn : (yR-y)/(yR-r) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hR.le)
    simp [axialCutoff, Real.smoothTransition.zero_of_nonpos hn]

private def radialCutoff (R : ℝ) (u : ℝ) : ℝ :=
  Real.smoothTransition ((R^2-u^2)/(R^2-(R/2)^2))

private theorem radialCutoff_smooth (R : ℝ) : ContDiff ℝ ∞ (radialCutoff R) := by
  unfold radialCutoff
  fun_prop

private theorem radialCutoff_bounds (R u : ℝ) :
    0 ≤ radialCutoff R u ∧ radialCutoff R u ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem radialCutoff_one (R : ℝ) (hR : 0 < R) (u : ℝ) (hu : |u| ≤ R/2) :
    radialCutoff R u = 1 := by
  have hden : 0 < R^2-(R/2)^2 := by nlinarith
  have hs : u^2 ≤ (R/2)^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg u) (by positivity)).mpr hu
  apply Real.smoothTransition.one_of_one_le
  exact (le_div_iff₀ hden).mpr (by nlinarith)

private theorem radialCutoff_zero (R : ℝ) (hR : 0 < R) (u : ℝ) (hu : R ≤ |u|) :
    radialCutoff R u = 0 := by
  have hden : 0 ≤ R^2-(R/2)^2 := by nlinarith
  have hs : R^2 ≤ u^2 := by simpa only [sq_abs] using (sq_le_sq₀ hR.le (abs_nonneg u)).mpr hu
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden

private theorem radialCutoff_derivative_bound (W : ℝ) (hW : 0 < W) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ w, |deriv (radialCutoff W) w| ≤ Cw := by
  have hc : Continuous (deriv (radialCutoff W)) :=
    (radialCutoff_smooth W).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (-W) W)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro w
  by_cases hw : w ∈ Icc (-W) W
  · simpa only [Real.norm_eq_abs] using (hC w hw).trans (le_max_left _ _)
  · have hwa : W < |w| := by
      have hn : ¬ |w| ≤ W := by simpa only [abs_le, mem_Icc] using hw
      exact lt_of_not_ge hn
    have he : radialCutoff W =ᶠ[𝓝 w] (fun _ => (0 : ℝ)) := by
      filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds hwa] with z hz
      exact radialCutoff_zero W hW z hz.le
    have hd : deriv (radialCutoff W) w = 0 :=
      ((hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq he).deriv
    rw [hd, abs_zero]
    exact le_max_right _ _

private structure CutoffData (h : Plane → ℝ) (c l r d η W : ℝ) where
  yL : ℝ
  yR : ℝ
  R : ℝ
  Cw : ℝ
  M : ℝ
  H : Plane → ℝ
  ηw : ℝ → ℝ
  yL_between : c < yL ∧ yL < l
  yR_between : r < yR ∧ yR < d
  R_pos : 0 < R
  R_graph : R ≤ η/4
  R_normal : R ≤ W/4
  Cw_nonneg : 0 ≤ Cw
  H_smooth : ContDiff ℝ ∞ H
  ηw_smooth : ContDiff ℝ ∞ ηw
  ηw_bounds : ∀ w, 0 ≤ ηw w ∧ ηw w ≤ 1
  ηw_one : ∀ w, |w| ≤ W/2 → ηw w = 1
  ηw_zero : ∀ w, W ≤ |w| → ηw w = 0
  ηw_deriv_bound : ∀ w, |deriv ηw w| ≤ Cw
  H_zero_axis : ∀ y, H (y,0) = 0
  H_zero_off : ∀ q ∉ Icc yL yR ×ˢ Icc (-R) R, H q = 0
  H_plateau : EqOn H h (Icc l r ×ˢ Icc (-R/2) (R/2))
  H_small_height : ∀ q, |H q| < W/2
  H_small_slope : ∀ q, |H q| * Cw < (1 : ℝ)/2
  M_nonneg : 0 ≤ M
  H_bound : ∀ q, |H q| ≤ M*R
  M_height : M*R < W/2
  M_slope : M*R*Cw < (1 : ℝ)/2

/-- Cutoffs and widths are actually constructed from raw local graph data. -/
private theorem exists_cutoffData (h : Plane → ℝ) (c l r d η W : ℝ)
    (hcl : c < l) (_hlr : l ≤ r) (hrd : r < d) (hη : 0 < η) (hW : 0 < W)
    (hf : ContDiffOn ℝ ∞ h (Ioo c d ×ˢ Ioo (-η) η))
    (hz : ∀ y ∈ Ioo c d, h (y,0) = 0) : Nonempty (CutoffData h c l r d η W) := by
  let yL := (c+l)/2
  let yR := (r+d)/2
  have hyL : c < yL ∧ yL < l := by dsimp [yL]; constructor <;> linarith
  have hyR : r < yR ∧ yR < d := by dsimp [yR]; constructor <;> linarith
  obtain ⟨M, hM, hb⟩ := CompactBoundaryStripGraph.exists_uniform_height_bound h c yL yR d η hyL.1 hyR.2 hη hf hz
  obtain ⟨Cw, hCw, hdb⟩ := radialCutoff_derivative_bound W hW
  let R := min (η/4) (min (W/4) (min ((W/2)/(4*(M+1))) (1/(8*(M+1)*(Cw+1)))))
  have hR : 0 < R := by dsimp [R]; positivity
  have hRg : R ≤ η/4 := min_le_left _ _
  have hRn : R ≤ W/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hRa : R ≤ (W/2)/(4*(M+1)) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hRb : R ≤ 1/(8*(M+1)*(Cw+1)) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hA : M*R < W/2 := by
    have hd : 0 < 4*(M+1) := by positivity
    have he := (le_div_iff₀ hd).mp hRa
    nlinarith [mul_nonneg hM hR.le]
  have hB : M*R*Cw < (1 : ℝ)/2 := by
    have hd : 0 < 8*(M+1)*(Cw+1) := by positivity
    have he := (le_div_iff₀ hd).mp hRb
    have h1 : 0 ≤ R*Cw := mul_nonneg hR.le hCw
    have h2 : 0 ≤ M*R := mul_nonneg hM hR.le
    have h3 : 0 ≤ M*R*Cw := mul_nonneg h2 hCw
    nlinarith
  let H : Plane → ℝ := fun q => axialCutoff yL l r yR q.1 * radialCutoff R q.2 * h q
  let K : Set Plane := Icc yL yR ×ˢ Icc (-R) R
  let T : Set Plane := Ioo c d ×ˢ Ioo (-η) η
  have hKc : IsClosed K := isClosed_Icc.prod isClosed_Icc
  have hTo : IsOpen T := isOpen_Ioo.prod isOpen_Ioo
  have hKT : K ⊆ T := by
    intro q hq
    exact ⟨⟨hyL.1.trans_le hq.1.1, hq.1.2.trans_lt hyR.2⟩,
      ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  have hHoff : ∀ q ∉ K, H q = 0 := by
    intro q hq
    by_cases hy : q.1 ∈ Icc yL yR
    · have hn : q.2 ∉ Icc (-R) R := fun he => hq ⟨hy, he⟩
      have hn' : R ≤ |q.2| := le_of_lt (lt_of_not_ge (by simpa only [abs_le, mem_Icc] using hn))
      simp [H, radialCutoff_zero R hR q.2 hn']
    · simp [H, axialCutoff_zero_off yL l r yR hyL.2 hyR.1 q.1 hy]
  have hHs : ContDiff ℝ ∞ H := by
    apply contDiff_iff_contDiffAt.mpr
    intro q
    by_cases hq : q ∈ T
    · have hh : ContDiffAt ℝ ∞ h q := (hf q hq).contDiffAt (hTo.mem_nhds hq)
      exact (((axialCutoff_smooth yL l r yR).comp contDiff_fst).contDiffAt.mul
        ((radialCutoff_smooth R).comp contDiff_snd).contDiffAt).mul hh
    · have hn : q ∉ K := fun he => hq (hKT he)
      have he : H =ᶠ[𝓝 q] (fun _ => (0 : ℝ)) := by
        filter_upwards [hKc.isOpen_compl.mem_nhds hn] with p hp
        exact hHoff p hp
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hHb : ∀ q, |H q| ≤ M*R := by
    intro q
    by_cases hq : q ∈ K
    · have hhalf : q ∈ Icc yL yR ×ˢ Icc (-η/2) (η/2) :=
        ⟨hq.1, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
      have he : |h q| ≤ M*|q.2| := by simpa only [Real.norm_eq_abs] using hb q hhalf
      have hr : |q.2| ≤ R := abs_le.mpr hq.2
      have hmul : |axialCutoff yL l r yR q.1 * radialCutoff R q.2| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg (axialCutoff_bounds _ _ _ _ _).1 (radialCutoff_bounds _ _).1)]
        exact (mul_le_of_le_one_left (radialCutoff_bounds _ _).1 (axialCutoff_bounds _ _ _ _ _).2).trans (radialCutoff_bounds _ _).2
      calc
        |H q| = |axialCutoff yL l r yR q.1 * radialCutoff R q.2| * |h q| := abs_mul _ _
        _ ≤ |h q| := mul_le_of_le_one_left (abs_nonneg _) hmul
        _ ≤ M*|q.2| := he
        _ ≤ M*R := mul_le_mul_of_nonneg_left hr hM
    · rw [hHoff q hq, abs_zero]
      exact mul_nonneg hM hR.le
  refine ⟨⟨yL, yR, R, Cw, M, H, radialCutoff W, hyL, hyR, hR, hRg, hRn, hCw,
    hHs, radialCutoff_smooth W, radialCutoff_bounds W, radialCutoff_one W hW,
    radialCutoff_zero W hW, hdb, ?_, hHoff, ?_, ?_, ?_, hM, hHb, hA, hB⟩⟩
  · intro y
    by_cases hy : y ∈ Icc yL yR
    · simp [H, hz y ⟨hyL.1.trans_le hy.1, hy.2.trans_lt hyR.2⟩]
    · simp [H, axialCutoff_zero_off yL l r yR hyL.2 hyR.1 y hy]
  · intro q hq
    have hr : |q.2| ≤ R/2 := abs_le.mpr ⟨by linarith [hq.2.1], hq.2.2⟩
    simp [H, axialCutoff_one yL l r yR hyL.2 hyR.1 q.1 hq.1, radialCutoff_one R hR q.2 hr]
  · intro q
    exact (hHb q).trans_lt hA
  · intro q
    exact (mul_le_mul_of_nonneg_right (hHb q) hCw).trans_lt hB

/-- Actual derivative of a literal vertical fiber for every real time. -/
theorem fiber_hasDerivAt (H : Plane → ℝ) (ηw : ℝ → ℝ)
    (hηw : ContDiff ℝ ∞ ηw) (t : ℝ) (q : Plane) (w : ℝ) :
    HasDerivAt (fiber H ηw t q)
      (1 - Real.smoothTransition t * H q * deriv ηw w) w := by
  have hd := (hηw.differentiable (by simp) w).hasDerivAt
  have hp := hd.const_mul (Real.smoothTransition t * H q)
  convert (hasDerivAt_id w).sub hp using 1
  rfl

/-- The transition, rather than raw t, gives a uniform all-real lower bound. -/
theorem fiber_slope_bound (H : Plane → ℝ) (ηw : ℝ → ℝ) (Cw : ℝ)
    (hd : ∀ w, |deriv ηw w| ≤ Cw)
    (hsmall : ∀ q, |H q| * Cw < (1 : ℝ)/2) (t : ℝ) (q : Plane) (w : ℝ) :
    (1 : ℝ)/2 ≤ 1 - Real.smoothTransition t * H q * deriv ηw w := by
  have hα := Real.smoothTransition.nonneg t
  have hα1 := Real.smoothTransition.le_one t
  have hm : Real.smoothTransition t * |H q| ≤ |H q| :=
    mul_le_of_le_one_left (abs_nonneg _) hα1
  have hab : |Real.smoothTransition t * H q * deriv ηw w| ≤ |H q| * Cw := by
    rw [abs_mul, abs_mul, abs_of_nonneg hα]
    exact mul_le_mul hm (hd w) (abs_nonneg _) (abs_nonneg _)
  have he := (le_abs_self (Real.smoothTransition t * H q * deriv ηw w)).trans hab
  linarith [hsmall q]

/-- Strict monotonicity is proved on the entire real fiber. -/
theorem fiber_strictMono (H : Plane → ℝ) (ηw : ℝ → ℝ) (Cw : ℝ)
    (hηw : ContDiff ℝ ∞ ηw) (hd : ∀ w, |deriv ηw w| ≤ Cw)
    (hsmall : ∀ q, |H q| * Cw < (1 : ℝ)/2) (t : ℝ) (q : Plane) :
    StrictMono (fiber H ηw t q) := by
  apply strictMono_of_hasDerivAt_pos (fiber_hasDerivAt H ηw hηw t q)
  intro w
  exact lt_of_lt_of_le (by norm_num) (fiber_slope_bound H ηw Cw hd hsmall t q w)

/-- Tail identity and the actual IVT give the unique real preimage. -/
theorem fiber_existsUnique (H : Plane → ℝ) (ηw : ℝ → ℝ) (W Cw : ℝ)
    (hW : 0 < W) (hηw : ContDiff ℝ ∞ ηw)
    (htail : ∀ w, W ≤ |w| → ηw w = 0)
    (hd : ∀ w, |deriv ηw w| ≤ Cw)
    (hsmall : ∀ q, |H q| * Cw < (1 : ℝ)/2)
    (t : ℝ) (q : Plane) (z : ℝ) : ∃! w : ℝ, fiber H ηw t q w = z := by
  let A := max W |z| + 1
  have hAW : W < A := by dsimp [A]; linarith [le_max_left W |z|]
  have hAz : |z| < A := by dsimp [A]; linarith [le_max_right W |z|]
  have hA : 0 < A := hW.trans hAW
  have hleft : fiber H ηw t q (-A) = -A := by
    simp [fiber, htail (-A) (by simpa [abs_neg, abs_of_pos hA] using hAW.le)]
  have hright : fiber H ηw t q A = A := by
    simp [fiber, htail A (by simpa [abs_of_pos hA] using hAW.le)]
  have hc : Continuous (fiber H ηw t q) :=
    (contDiff_id.sub (contDiff_const.mul hηw)).continuous
  have hz : z ∈ Icc (fiber H ηw t q (-A)) (fiber H ηw t q A) := by
    rw [hleft, hright]
    exact ⟨by linarith [neg_abs_le z], by linarith [le_abs_self z]⟩
  obtain ⟨w, _, hw⟩ := intermediate_value_Icc (show -A ≤ A by linarith) hc.continuousOn hz
  refine ⟨w, hw, ?_⟩
  intro w' hw'
  exact (fiber_strictMono H ηw Cw hηw hd hsmall t q).injective (hw'.trans hw.symm)

/-- Total chosen fiber inverse. Its inverse laws are theorems, not input fields. -/
def fiberInverse (H : Plane → ℝ) (ηw : ℝ → ℝ) (t : ℝ) (q : Plane) (z : ℝ) : ℝ :=
  by
  classical
  exact if hu : ∃! w : ℝ, fiber H ηw t q w = z then Classical.choose hu.exists else z

def inverse (H : Plane → ℝ) (ηw : ℝ → ℝ) (t : ℝ) (p : Space) : Space :=
  ![p 0, p 1, fiberInverse H ηw t (p 0, p 1) (p 2)]

@[simp] theorem inverse_y (H : Plane → ℝ) (ηw : ℝ → ℝ) (t : ℝ) (p : Space) :
    inverse H ηw t p 0 = p 0 := rfl
@[simp] theorem inverse_r (H : Plane → ℝ) (ηw : ℝ → ℝ) (t : ℝ) (p : Space) :
    inverse H ηw t p 1 = p 1 := rfl

private theorem fiberInverse_spec (H : Plane → ℝ) (ηw : ℝ → ℝ) (W Cw : ℝ)
    (hW : 0 < W) (hηw : ContDiff ℝ ∞ ηw)
    (htail : ∀ w, W ≤ |w| → ηw w = 0) (hd : ∀ w, |deriv ηw w| ≤ Cw)
    (hsmall : ∀ q, |H q| * Cw < (1 : ℝ)/2) (t : ℝ) (q : Plane) (z : ℝ) :
    fiber H ηw t q (fiberInverse H ηw t q z) = z := by
  have hu := fiber_existsUnique H ηw W Cw hW hηw htail hd hsmall t q z
  classical
  rw [fiberInverse, dite_eq_left hu]
  exact Classical.choose_spec hu.exists

theorem shear_inverse (H : Plane → ℝ) (ηw : ℝ → ℝ) (W Cw : ℝ)
    (hW : 0 < W) (hηw : ContDiff ℝ ∞ ηw)
    (htail : ∀ w, W ≤ |w| → ηw w = 0) (hd : ∀ w, |deriv ηw w| ≤ Cw)
    (hsmall : ∀ q, |H q| * Cw < (1 : ℝ)/2) (t : ℝ) (p : Space) :
    shear H ηw t (inverse H ηw t p) = p := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact fiberInverse_spec H ηw W Cw hW hηw htail hd hsmall t (p 0,p 1) (p 2)

theorem inverse_shear (H : Plane → ℝ) (ηw : ℝ → ℝ) (W Cw : ℝ)
    (hW : 0 < W) (hηw : ContDiff ℝ ∞ ηw)
    (htail : ∀ w, W ≤ |w| → ηw w = 0) (hd : ∀ w, |deriv ηw w| ≤ Cw)
    (hsmall : ∀ q, |H q| * Cw < (1 : ℝ)/2) (t : ℝ) (p : Space) :
    inverse H ηw t (shear H ηw t p) = p := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · apply (fiber_strictMono H ηw Cw hηw hd hsmall t (p 0,p 1)).injective
    exact fiberInverse_spec H ηw W Cw hW hηw htail hd hsmall t (p 0,p 1)
      (fiber H ηw t (p 0,p 1) (p 2))

theorem shear_bijective (H : Plane → ℝ) (ηw : ℝ → ℝ) (W Cw : ℝ)
    (hW : 0 < W) (hηw : ContDiff ℝ ∞ ηw)
    (htail : ∀ w, W ≤ |w| → ηw w = 0) (hd : ∀ w, |deriv ηw w| ≤ Cw)
    (hsmall : ∀ q, |H q| * Cw < (1 : ℝ)/2) (t : ℝ) : Bijective (shear H ηw t) :=
  ⟨Function.LeftInverse.injective (inverse_shear H ηw W Cw hW hηw htail hd hsmall t),
    Function.RightInverse.surjective (shear_inverse H ηw W Cw hW hηw htail hd hsmall t)⟩

def jointMap (H : Plane → ℝ) (ηw : ℝ → ℝ) (q : Joint) : Joint :=
  (q.1, shear H ηw q.1 q.2)

def jointInverse (H : Plane → ℝ) (ηw : ℝ → ℝ) (q : Joint) : Joint :=
  (q.1, inverse H ηw q.1 q.2)

private def verticalVector : Joint := (0, ![0,0,1])
private def verticalLine : ℝ →L[ℝ] Joint :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight verticalVector
private def lastProjection : Joint →L[ℝ] ℝ :=
  (SupportedNormalTubeRotation.coordinate 2).comp (ContinuousLinearMap.snd ℝ ℝ Space)
private def baseProjection : Joint →L[ℝ] Joint :=
  ContinuousLinearMap.id ℝ Joint - verticalLine.comp lastProjection

private theorem baseProjection_apply (v : Joint) :
    baseProjection v = (v.1, ![v.2 0,v.2 1,0]) := by
  apply Prod.ext
  · simp [baseProjection, verticalLine, verticalVector, lastProjection]
  · ext i
    fin_cases i <;> simp [baseProjection, verticalLine, verticalVector, lastProjection,
      SupportedNormalTubeRotation.coordinate]

private theorem joint_triangular_isInvertible (A : Joint →L[ℝ] Joint) (k : ℝ)
    (hk : k ≠ 0)
    (hbase : ∀ v, (A v).1 = v.1 ∧ (A v).2 0 = v.2 0 ∧ (A v).2 1 = v.2 1)
    (hvertical : A verticalVector = (0, ![0,0,k])) : A.IsInvertible := by
  let row : Joint →L[ℝ] ℝ := lastProjection.comp A
  let B : Joint →L[ℝ] Joint := baseProjection +
    (k⁻¹ • verticalLine).comp (lastProjection - row.comp baseProjection)
  have hA : ∀ v, A v = (v.1, ![v.2 0,v.2 1, row (baseProjection v) + k * v.2 2]) := by
    intro v
    have hv : v = baseProjection v + (v.2 2) • verticalVector := by
      rw [baseProjection_apply]
      apply Prod.ext
      · simp [verticalVector]
      · ext i
        fin_cases i <;> simp [verticalVector]
    apply Prod.ext
    · exact (hbase v).1
    · ext i
      fin_cases i
      · exact (hbase v).2.1
      · exact (hbase v).2.2
      · have hlin : A v = A (baseProjection v) + (v.2 2) • A verticalVector := calc
          A v = A (baseProjection v + (v.2 2) • verticalVector) := congrArg A hv
          _ = _ := by rw [map_add,map_smul]
        have he := congrArg (fun z : Joint => z.2 2) hlin
        simpa [row,lastProjection,hvertical,SupportedNormalTubeRotation.coordinate,mul_comm] using he
  have hB : ∀ v, B v = (v.1, ![v.2 0,v.2 1,k⁻¹ * (v.2 2 - row (baseProjection v))]) := by
    intro v
    change baseProjection v + (k⁻¹ • verticalLine) ((lastProjection-row.comp baseProjection) v) = _
    apply Prod.ext
    · simp [baseProjection_apply,verticalLine,verticalVector]
    · ext i
      fin_cases i <;> simp [baseProjection_apply,verticalLine,verticalVector,lastProjection,
        SupportedNormalTubeRotation.coordinate]
  have hbaseB : ∀ v, baseProjection (B v) = baseProjection v := by
    intro v
    rw [baseProjection_apply,hB,baseProjection_apply]
    rfl
  have hbaseA : ∀ v, baseProjection (A v) = baseProjection v := by
    intro v
    rw [baseProjection_apply,hA,baseProjection_apply]
    rfl
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := B)
  · apply ContinuousLinearMap.ext
    intro v
    change A (B v) = v
    rw [hA,hbaseB,hB]
    apply Prod.ext
    · rfl
    · ext i
      fin_cases i
      · rfl
      · rfl
      · change row (baseProjection v) + k * (k⁻¹ * (v.2 2-row (baseProjection v))) = v.2 2
        field_simp [hk]
        ring
  · apply ContinuousLinearMap.ext
    intro v
    change B (A v) = v
    rw [hB,hbaseA,hA]
    apply Prod.ext
    · rfl
    · ext i
      fin_cases i
      · rfl
      · rfl
      · change k⁻¹ * ((row (baseProjection v)+k*v.2 2)-row (baseProjection v)) = v.2 2
        field_simp [hk]
        ring
/-- The actual joint map has an actual triangular invertible differential. -/
theorem jointMap_fderiv_isInvertible (H : Plane → ℝ) (ηw : ℝ → ℝ) (Cw : ℝ)
    (hH : ContDiff ℝ ∞ H) (hηw : ContDiff ℝ ∞ ηw)
    (hd : ∀ w, |deriv ηw w| ≤ Cw)
    (hsmall : ∀ q, |H q| * Cw < (1 : ℝ)/2) (q : Joint) :
    (fderiv ℝ (jointMap H ηw) q).IsInvertible := by
  have hs : ContDiff ℝ ∞ (jointMap H ηw) := contDiff_fst.prodMk (shear_joint_smooth H ηw hH hηw)
  have hJ := (hs.differentiable (by simp) q).hasFDerivAt
  let A := fderiv ℝ (jointMap H ηw) q
  let k := 1 - Real.smoothTransition q.1 * H (q.2 0,q.2 1) * deriv ηw (q.2 2)
  have hk : k ≠ 0 := (lt_of_lt_of_le (by norm_num) (fiber_slope_bound H ηw Cw hd hsmall q.1 (q.2 0,q.2 1) (q.2 2))).ne'
  have ht : (ContinuousLinearMap.fst ℝ ℝ Space).comp A = ContinuousLinearMap.fst ℝ ℝ Space := by
    have he := ((ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt).comp q hJ
    change HasFDerivAt (fun p : Joint => p.1) ((ContinuousLinearMap.fst ℝ ℝ Space).comp A) q at he
    exact he.unique ((ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt)
  have hy : ∀ i : Fin 3, i = 0 ∨ i = 1 →
      ((SupportedNormalTubeRotation.coordinate i).comp (ContinuousLinearMap.snd ℝ ℝ Space)).comp A =
      (SupportedNormalTubeRotation.coordinate i).comp (ContinuousLinearMap.snd ℝ ℝ Space) := by
    intro i hi
    let P := (SupportedNormalTubeRotation.coordinate i).comp (ContinuousLinearMap.snd ℝ ℝ Space)
    have he := (P.hasFDerivAt).comp q hJ
    have hfun : P ∘ jointMap H ηw = P := by
      funext p
      rcases hi with rfl | rfl <;> rfl
    rw [hfun] at he
    exact he.unique (P.hasFDerivAt)
  have hbase : ∀ v, (A v).1 = v.1 ∧ (A v).2 0 = v.2 0 ∧ (A v).2 1 = v.2 1 := by
    intro v
    exact ⟨congrArg (fun P : Joint →L[ℝ] ℝ => P v) ht,
      congrArg (fun P : Joint →L[ℝ] ℝ => P v) (hy 0 (Or.inl rfl)),
      congrArg (fun P : Joint →L[ℝ] ℝ => P v) (hy 1 (Or.inr rfl))⟩
  let path : ℝ → Joint := fun w => (q.1, ![q.2 0,q.2 1,w])
  have hp : HasDerivAt path verticalVector (q.2 2) := by
    apply (hasDerivAt_const _ _).prodMk
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id _
  have hpq : path (q.2 2) = q := by
    apply Prod.ext
    · rfl
    · ext i
      fin_cases i <;> rfl
  have hJpath : HasFDerivAt (jointMap H ηw) A (path (q.2 2)) := by rw [hpq]; exact hJ
  have hc := hJpath.comp_hasDerivAt (q.2 2) hp
  have hactual : HasDerivAt (jointMap H ηw ∘ path) (0, ![0,0,k]) (q.2 2) := by
    apply (hasDerivAt_const _ _).prodMk
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact fiber_hasDerivAt H ηw hηw q.1 (q.2 0,q.2 1) (q.2 2)
  exact joint_triangular_isInvertible A k hk hbase (hc.unique hactual)

/-- Joint C∞ inverse comes from the actual 4D parameter IFT and proved global uniqueness. -/
theorem inverse_joint_smooth (H : Plane → ℝ) (ηw : ℝ → ℝ) (W Cw : ℝ)
    (hW : 0 < W) (hH : ContDiff ℝ ∞ H) (hηw : ContDiff ℝ ∞ ηw)
    (htail : ∀ w, W ≤ |w| → ηw w = 0) (hd : ∀ w, |deriv ηw w| ≤ Cw)
    (hsmall : ∀ q, |H q| * Cw < (1 : ℝ)/2) :
    ContDiff ℝ ∞ (fun q : Joint => inverse H ηw q.1 q.2) := by
  have hleft : LeftInverse (jointInverse H ηw) (jointMap H ηw) := by
    intro q
    exact Prod.ext rfl (inverse_shear H ηw W Cw hW hηw htail hd hsmall q.1 q.2)
  have hright : RightInverse (jointInverse H ηw) (jointMap H ηw) := by
    intro q
    exact Prod.ext rfl (shear_inverse H ηw W Cw hW hηw htail hd hsmall q.1 q.2)
  have hs : ContDiff ℝ ∞ (jointMap H ηw) := contDiff_fst.prodMk (shear_joint_smooth H ηw hH hηw)
  have hi : ContDiff ℝ ∞ (jointInverse H ηw) := by
    apply contDiff_iff_contDiffAt.mpr
    intro q
    let a := jointInverse H ηw q
    have ha : jointMap H ηw a = q := hright q
    have hAt := hs.contDiffAt (x := a)
    obtain ⟨A, hA⟩ := jointMap_fderiv_isInvertible H ηw Cw hH hηw hd hsmall a
    have hdf : HasFDerivAt (jointMap H ηw) (A : Joint →L[ℝ] Joint) a := by
      rw [hA]
      exact (hAt.differentiableAt (by simp)).hasFDerivAt
    let e := hAt.toOpenPartialHomeomorph (jointMap H ηw) hdf (by simp)
    have heFun : (e : Joint → Joint) = jointMap H ηw := rfl
    have hq : q ∈ e.target := by
      rw [← ha]
      exact hAt.image_mem_toOpenPartialHomeomorph_target hdf (by simp)
    have hInv : ContDiffAt ℝ ∞ (e.symm : Joint → Joint) q := by
      apply e.contDiffAt_symm hq
      · have hpoint : e.symm q = a := by
          apply hleft.injective
          simpa only [heFun,ha] using e.right_inv hq
        simpa only [heFun,hpoint] using hdf
      · have hpoint : e.symm q = a := by
          apply hleft.injective
          simpa only [heFun,ha] using e.right_inv hq
        simpa only [heFun,hpoint] using hAt
    have he : jointInverse H ηw =ᶠ[𝓝 q] (e.symm : Joint → Joint) := by
      filter_upwards [e.open_target.mem_nhds hq] with p hp
      apply hleft.injective
      exact (hright p).trans (by simpa only [heFun] using (e.right_inv hp).symm)
    exact hInv.congr_of_eventuallyEq he
  exact contDiff_snd.comp hi

private def buildDiffeomorph (H : Plane → ℝ) (ηw : ℝ → ℝ) (W Cw : ℝ)
    (hW : 0 < W) (hH : ContDiff ℝ ∞ H) (hηw : ContDiff ℝ ∞ ηw)
    (htail : ∀ w, W ≤ |w| → ηw w = 0) (hd : ∀ w, |deriv ηw w| ≤ Cw)
    (hsmall : ∀ q, |H q| * Cw < (1 : ℝ)/2) (t : ℝ) :
    Space ≃ₘ⟮𝓘(ℝ,Space),𝓘(ℝ,Space)⟯ Space where
  toEquiv :=
    { toFun := shear H ηw t
      invFun := inverse H ηw t
      left_inv := inverse_shear H ηw W Cw hW hηw htail hd hsmall t
      right_inv := shear_inverse H ηw W Cw hW hηw htail hd hsmall t }
  contMDiff_toFun := ((shear_joint_smooth H ηw hH hηw).comp (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun := ((inverse_joint_smooth H ηw W Cw hW hH hηw htail hd hsmall).comp
    (contDiff_const.prodMk contDiff_id)).contMDiff

private def buildMotion (H : Plane → ℝ) (ηw : ℝ → ℝ) (W Cw : ℝ)
    (hW : 0 < W) (hH : ContDiff ℝ ∞ H) (hηw : ContDiff ℝ ∞ ηw)
    (htail : ∀ w, W ≤ |w| → ηw w = 0) (hd : ∀ w, |deriv ηw w| ≤ Cw)
    (hsmall : ∀ q, |H q| * Cw < (1 : ℝ)/2) : TauCeti.Diffeotopy 𝓘(ℝ,Space) ∞ Space := by
  have ht : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Space)) 𝓘(ℝ,ℝ) ∞
      (fun q : unitInterval × Space => (q.1 : ℝ)) := contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have hp : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Space)) 𝓘(ℝ,Joint) ∞
      (fun q : unitInterval × Space => ((q.1 : ℝ),q.2)) := ht.prodMk_space contMDiff_snd
  exact
    { toDiffeomorph :=
        { toEquiv :=
            { toFun := fun q => (q.1,shear H ηw (q.1 : ℝ) q.2)
              invFun := fun q => (q.1,inverse H ηw (q.1 : ℝ) q.2)
              left_inv := fun q => Prod.ext rfl (inverse_shear H ηw W Cw hW hηw htail hd hsmall (q.1 : ℝ) q.2)
              right_inv := fun q => Prod.ext rfl (shear_inverse H ηw W Cw hW hηw htail hd hsmall (q.1 : ℝ) q.2) }
          contMDiff_toFun := contMDiff_fst.prodMk ((shear_joint_smooth H ηw hH hηw).contMDiff.comp hp)
          contMDiff_invFun := contMDiff_fst.prodMk ((inverse_joint_smooth H ηw W Cw hW hH hηw htail hd hsmall).contMDiff.comp hp) }
      fst_apply := fun _ => rfl
      snd_apply_zero' := shear_zero H ηw }

theorem box_isClosed (yL yR R W : ℝ) : IsClosed (box yL yR R W) :=
  ((isClosed_Icc.preimage (SupportedNormalTubeRotation.coordinate 0).continuous).inter
    ((isClosed_le (SupportedNormalTubeRotation.coordinate 1).continuous.abs continuous_const).inter
      (isClosed_le (SupportedNormalTubeRotation.coordinate 2).continuous.abs continuous_const)))

theorem box_isCompact (yL yR R W : ℝ) : IsCompact (box yL yR R W) := by
  let B : Fin 3 → Set ℝ := fun i => if i = 0 then Icc yL yR else if i = 1 then Icc (-R) R else Icc (-W) W
  have hb : IsCompact {p : Space | ∀ i, p i ∈ B i} := by
    apply isCompact_pi_infinite
    intro i
    fin_cases i <;> simpa [B] using (isCompact_Icc : IsCompact (Icc _ _))
  apply hb.of_isClosed_subset (box_isClosed yL yR R W)
  intro p hp i
  fin_cases i
  · exact hp.1
  · exact abs_le.mp hp.2.1
  · exact abs_le.mp hp.2.2

private theorem shear_eq_self_off_box (H : Plane → ℝ) (ηw : ℝ → ℝ) (yL yR R W : ℝ)
    (hHoff : ∀ q ∉ Icc yL yR ×ˢ Icc (-R) R, H q = 0)
    (htail : ∀ w, W ≤ |w| → ηw w = 0) (t : ℝ) (p : Space)
    (hp : p ∉ box yL yR R W) : shear H ηw t p = p := by
  have he : H (p 0,p 1) = 0 ∨ ηw (p 2) = 0 := by
    by_cases hq : (p 0,p 1) ∈ Icc yL yR ×ˢ Icc (-R) R
    · right
      have hn : ¬ |p 2| ≤ W := fun hw => hp ⟨hq.1,abs_le.mpr hq.2,hw⟩
      exact htail (p 2) (le_of_lt (lt_of_not_ge hn))
    · exact Or.inl (hHoff _ hq)
  ext i
  fin_cases i
  · rfl
  · rfl
  · rcases he with he | he <;> simp [shear,fiber,he]

private theorem shear_box (H : Plane → ℝ) (ηw : ℝ → ℝ) (yL yR R W Cw : ℝ)
    (hW : 0 < W) (hηw : ContDiff ℝ ∞ ηw)
    (htail : ∀ w, W ≤ |w| → ηw w = 0) (hd : ∀ w, |deriv ηw w| ≤ Cw)
    (hsmall : ∀ q, |H q| * Cw < (1 : ℝ)/2) (t : ℝ) (p : Space)
    (hp : p ∈ box yL yR R W) : shear H ηw t p ∈ box yL yR R W := by
  have hm := (fiber_strictMono H ηw Cw hηw hd hsmall t (p 0,p 1)).monotone
  have hlo : fiber H ηw t (p 0,p 1) (-W) = -W := by
    simp [fiber, htail (-W) (by simp [abs_of_pos hW])]
  have hhi : fiber H ηw t (p 0,p 1) W = W := by
    simp [fiber, htail W (by simp [abs_of_pos hW])]
  have hw := abs_le.mp hp.2.2
  refine ⟨hp.1,hp.2.1,abs_le.mpr ⟨?_,?_⟩⟩
  · simpa only [hlo,shear_w] using hm hw.1
  · simpa only [hhi,shear_w] using hm hw.2

private theorem inverse_box (H : Plane → ℝ) (ηw : ℝ → ℝ) (yL yR R W Cw : ℝ)
    (hW : 0 < W) (hηw : ContDiff ℝ ∞ ηw)
    (htail : ∀ w, W ≤ |w| → ηw w = 0) (hd : ∀ w, |deriv ηw w| ≤ Cw)
    (hsmall : ∀ q, |H q| * Cw < (1 : ℝ)/2) (t : ℝ) (p : Space)
    (hp : p ∈ box yL yR R W) : inverse H ηw t p ∈ box yL yR R W := by
  have hm := fiber_strictMono H ηw Cw hηw hd hsmall t (p 0,p 1)
  have hlo : fiber H ηw t (p 0,p 1) (-W) = -W := by
    simp [fiber, htail (-W) (by simp [abs_of_pos hW])]
  have hhi : fiber H ηw t (p 0,p 1) W = W := by
    simp [fiber, htail W (by simp [abs_of_pos hW])]
  have hi := fiberInverse_spec H ηw W Cw hW hηw htail hd hsmall t (p 0,p 1) (p 2)
  have hw := abs_le.mp hp.2.2
  refine ⟨hp.1,hp.2.1,abs_le.mpr ⟨?_,?_⟩⟩
  · change -W ≤ fiberInverse H ηw t (p 0,p 1) (p 2)
    apply hm.le_iff_le.mp
    simpa only [hlo,hi] using hw.1
  · change fiberInverse H ηw t (p 0,p 1) (p 2) ≤ W
    apply hm.le_iff_le.mp
    simpa only [hhi,hi] using hw.2

/-- Output of the proved raw-graph construction, never an assumed input certificate. -/
structure Realization (h : Plane → ℝ) (c l r d η W : ℝ) where
  yL : ℝ
  yR : ℝ
  R : ℝ
  Cw : ℝ
  M : ℝ
  H : Plane → ℝ
  ηw : ℝ → ℝ
  yL_between : c < yL ∧ yL < l
  yR_between : r < yR ∧ yR < d
  R_pos : 0 < R
  R_graph : R ≤ η/4
  R_normal : R ≤ W/4
  H_smooth : ContDiff ℝ ∞ H
  H_compact : HasCompactSupport H
  ηw_smooth : ContDiff ℝ ∞ ηw
  ηw_compact : HasCompactSupport ηw
  ηw_one : ∀ w, |w| ≤ W/2 → ηw w = 1
  ηw_zero : ∀ w, W ≤ |w| → ηw w = 0
  Cw_nonneg : 0 ≤ Cw
  ηw_deriv_bound : ∀ w, |deriv ηw w| ≤ Cw
  M_nonneg : 0 ≤ M
  height_bound : ∀ q, |H q| ≤ M*R
  M_height : M*R < W/2
  M_slope : M*R*Cw < (1 : ℝ)/2
  ηw_bounds : ∀ w, 0 ≤ ηw w ∧ ηw w ≤ 1
  height_small : ∀ q, |H q| < W/2
  slope_small : ∀ q, |H q| * Cw < (1 : ℝ)/2
  height_plateau : EqOn H h (Icc l r ×ˢ Icc (-R/2) (R/2))
  height_axis : ∀ y, H (y,0) = 0
  slope_bound : ∀ t q w, (1 : ℝ)/2 ≤ 1-Real.smoothTransition t*H q*deriv ηw w
  partial_w_bound : ∀ t q w, (1 : ℝ)/2 ≤ deriv (fiber H ηw t q) w
  bijective : ∀ t, Bijective (shear H ηw t)
  inverse_left : ∀ t p, inverse H ηw t (shear H ηw t p) = p
  inverse_right : ∀ t p, shear H ηw t (inverse H ηw t p) = p
  inverse_smooth : ContDiff ℝ ∞ (fun q : Joint => inverse H ηw q.1 q.2)
  slices : ℝ → (Space ≃ₘ⟮𝓘(ℝ,Space),𝓘(ℝ,Space)⟯ Space)
  slices_apply : ∀ t p, slices t p = shear H ηw t p
  motion : TauCeti.Diffeotopy 𝓘(ℝ,Space) ∞ Space
  motion_apply : ∀ q : unitInterval × Space, motion q = shear H ηw (q.1 : ℝ) q.2
  axis_fixed : ∀ t y w, shear H ηw t ![y,0,w] = ![y,0,w]
  inverse_axis_fixed : ∀ t y w, inverse H ηw t ![y,0,w] = ![y,0,w]
  flat_half_strip : ∀ q ∈ Icc l r ×ˢ Icc 0 (R/2), shear H ηw 1 (graphPoint h q) = ![q.1,q.2,0]
  box_forward : ∀ t, shear H ηw t '' box yL yR R W = box yL yR R W
  box_inverse : ∀ t, (inverse H ηw t) '' box yL yR R W = box yL yR R W
  off_box : ∀ t p, p ∉ box yL yR R W → shear H ηw t p = p ∧ inverse H ηw t p = p
  support_forward : ∀ t, tsupport (fun p => shear H ηw t p-p) ⊆ box yL yR R W
  support_inverse : ∀ t, tsupport (fun p => inverse H ηw t p-p) ⊆ box yL yR R W

/-- Actual local graph data construct all widths, cutoffs, inverses and native motion. -/
theorem exists_supported_graph_shear (h : Plane → ℝ) (c l r d η W : ℝ)
    (hcl : c < l) (hlr : l ≤ r) (hrd : r < d) (hη : 0 < η) (hW : 0 < W)
    (hf : ContDiffOn ℝ ∞ h (Ioo c d ×ˢ Ioo (-η) η))
    (hz : ∀ y ∈ Ioo c d, h (y,0) = 0) : Nonempty (Realization h c l r d η W) := by
  obtain ⟨D⟩ := exists_cutoffData h c l r d η W hcl hlr hrd hη hW hf hz
  have hleft := inverse_shear D.H D.ηw W D.Cw hW D.ηw_smooth D.ηw_zero D.ηw_deriv_bound D.H_small_slope
  have hright := shear_inverse D.H D.ηw W D.Cw hW D.ηw_smooth D.ηw_zero D.ηw_deriv_bound D.H_small_slope
  have hHsupport : tsupport D.H ⊆ Icc D.yL D.yR ×ˢ Icc (-D.R) D.R := by
    apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
    intro q hq
    by_contra hn
    exact hq (D.H_zero_off q hn)
  have hηsupport : tsupport D.ηw ⊆ Icc (-W) W := by
    apply closure_minimal _ isClosed_Icc
    intro w hw
    by_contra hn
    have hwa : W ≤ |w| := le_of_lt (lt_of_not_ge (by simpa only [abs_le,mem_Icc] using hn))
    exact hw (D.ηw_zero w hwa)
  have hOff : ∀ t p, p ∉ box D.yL D.yR D.R W → shear D.H D.ηw t p = p ∧ inverse D.H D.ηw t p = p := by
    intro t p hp
    have he := shear_eq_self_off_box D.H D.ηw D.yL D.yR D.R W D.H_zero_off D.ηw_zero t p hp
    refine ⟨he,?_⟩
    simpa only [he] using hleft t p
  have hFbox := shear_box D.H D.ηw D.yL D.yR D.R W D.Cw hW D.ηw_smooth D.ηw_zero D.ηw_deriv_bound D.H_small_slope
  have hIbox := inverse_box D.H D.ηw D.yL D.yR D.R W D.Cw hW D.ηw_smooth D.ηw_zero D.ηw_deriv_bound D.H_small_slope
  refine ⟨{
    yL := D.yL, yR := D.yR, R := D.R, Cw := D.Cw, M := D.M, H := D.H, ηw := D.ηw
    yL_between := D.yL_between, yR_between := D.yR_between
    R_pos := D.R_pos, R_graph := D.R_graph, R_normal := D.R_normal
    H_smooth := D.H_smooth
    H_compact := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport _) hHsupport
    ηw_smooth := D.ηw_smooth
    ηw_compact := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hηsupport
    ηw_one := D.ηw_one, ηw_zero := D.ηw_zero
    Cw_nonneg := D.Cw_nonneg, ηw_deriv_bound := D.ηw_deriv_bound
    M_nonneg := D.M_nonneg, height_bound := D.H_bound, M_height := D.M_height, M_slope := D.M_slope
    ηw_bounds := D.ηw_bounds
    height_small := D.H_small_height, slope_small := D.H_small_slope
    height_plateau := D.H_plateau, height_axis := D.H_zero_axis
    slope_bound := fiber_slope_bound D.H D.ηw D.Cw D.ηw_deriv_bound D.H_small_slope
    partial_w_bound := by
      intro t q w
      rw [(fiber_hasDerivAt D.H D.ηw D.ηw_smooth t q w).deriv]
      exact fiber_slope_bound D.H D.ηw D.Cw D.ηw_deriv_bound D.H_small_slope t q w
    bijective := shear_bijective D.H D.ηw W D.Cw hW D.ηw_smooth D.ηw_zero D.ηw_deriv_bound D.H_small_slope
    inverse_left := hleft, inverse_right := hright
    inverse_smooth := inverse_joint_smooth D.H D.ηw W D.Cw hW D.H_smooth D.ηw_smooth D.ηw_zero D.ηw_deriv_bound D.H_small_slope
    slices := buildDiffeomorph D.H D.ηw W D.Cw hW D.H_smooth D.ηw_smooth D.ηw_zero D.ηw_deriv_bound D.H_small_slope
    slices_apply := fun _ _ => rfl
    motion := buildMotion D.H D.ηw W D.Cw hW D.H_smooth D.ηw_smooth D.ηw_zero D.ηw_deriv_bound D.H_small_slope
    motion_apply := fun _ => rfl
    axis_fixed := ?_
    inverse_axis_fixed := ?_
    flat_half_strip := ?_
    box_forward := ?_
    box_inverse := ?_
    off_box := hOff
    support_forward := ?_
    support_inverse := ?_ }⟩
  · intro t y w
    ext i
    fin_cases i <;> simp [shear,fiber,D.H_zero_axis]
  · intro t y w
    have he : shear D.H D.ηw t ![y,0,w] = ![y,0,w] := by
      ext i
      fin_cases i <;> simp [shear,fiber,D.H_zero_axis]
    simpa only [he] using hleft t ![y,0,w]
  · intro q hq
    have hq' : q ∈ Icc l r ×ˢ Icc (-D.R/2) (D.R/2) := ⟨hq.1,⟨by linarith [D.R_pos,hq.2.1],hq.2.2⟩⟩
    have he := D.H_plateau hq'
    have hh : |h q| ≤ W/2 := by rw [← he]; exact (D.H_small_height q).le
    have hw := D.ηw_one (h q) hh
    ext i
    fin_cases i <;> simp [shear,graphPoint,fiber,he,hw]
  · intro t
    apply Subset.antisymm
    · rintro p ⟨q,hq,rfl⟩
      exact hFbox t q hq
    · intro p hp
      exact ⟨inverse D.H D.ηw t p,hIbox t p hp,hright t p⟩
  · intro t
    apply Subset.antisymm
    · rintro p ⟨q,hq,rfl⟩
      exact hIbox t q hq
    · intro p hp
      exact ⟨shear D.H D.ηw t p,hFbox t p hp,hleft t p⟩
  · intro t
    apply closure_minimal _ (box_isClosed _ _ _ _)
    intro p hp
    by_contra hn
    exact hp (sub_eq_zero.mpr (hOff t p hn).1)
  · intro t
    apply closure_minimal _ (box_isClosed _ _ _ _)
    intro p hp
    by_contra hn
    exact hp (sub_eq_zero.mpr (hOff t p hn).2)

/-- The built shear preserves the actual source-side halfspace for all real times. -/
theorem shear_halfspace (H : Plane → ℝ) (ηw : ℝ → ℝ) (t : ℝ) (p : Space) :
    (0 ≤ shear H ηw t p 1) ↔ (0 ≤ p 1) := Iff.rfl

/-- A proved support box fits any caller-selected sufficiently wide round normal tube. -/
theorem box_subset_roundTube (yL yR R W ρ : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hρ : 0 < ρ) (hRW : R ≤ W/4) (hWρ : W ≤ ρ/2) :
    box yL yR R W ⊆ {p : Space | p 0 ∈ Icc yL yR ∧ (p 1)^2+(p 2)^2 ≤ ρ^2} := by
  intro p hp
  refine ⟨hp.1,?_⟩
  have hr : (p 1)^2 ≤ R^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hR).mpr hp.2.1
  have hw : (p 2)^2 ≤ W^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hW).mpr hp.2.2
  nlinarith

/-- The actual supremum of the absolute scalar derivative. -/
def derivativeSup (ηw : ℝ → ℝ) : ℝ := sSup (Set.range (fun w => |deriv ηw w|))

theorem derivativeSup_bound (ηw : ℝ → ℝ) (Cw : ℝ) (hd : ∀ w, |deriv ηw w| ≤ Cw) :
    0 ≤ derivativeSup ηw ∧ derivativeSup ηw ≤ Cw := by
  have hb : BddAbove (Set.range (fun w => |deriv ηw w|)) := by
    refine ⟨Cw,?_⟩
    rintro z ⟨w,rfl⟩
    exact hd w
  have hn : (Set.range (fun w => |deriv ηw w|)).Nonempty := ⟨|deriv ηw 0|,0,rfl⟩
  unfold derivativeSup
  refine ⟨(abs_nonneg _).trans (le_csSup hb ⟨0,rfl⟩),csSup_le hn ?_⟩
  rintro z ⟨w,rfl⟩
  exact hd w

/-- The construction meets the literal derivative-supremum smallness bound. -/
theorem Realization.height_derivativeSup_small (h : Plane → ℝ) (c l r d η W : ℝ)
    (D : Realization h c l r d η W) (q : Plane) :
    |D.H q| * derivativeSup D.ηw < (1 : ℝ)/2 :=
  (mul_le_mul_of_nonneg_left (derivativeSup_bound D.ηw D.Cw D.ηw_deriv_bound).2
    (abs_nonneg _)).trans_lt (D.slope_small q)

/-- Exact negative-time behavior follows from the literal smooth transition. -/
theorem shear_of_nonpos (H : Plane → ℝ) (ηw : ℝ → ℝ) (t : ℝ) (ht : t ≤ 0) (p : Space) :
    shear H ηw t p = p := by
  ext i
  fin_cases i <;> simp [shear,fiber,Real.smoothTransition.zero_of_nonpos ht]

/-- All times at least one equal the actual final shear. -/
theorem shear_of_one_le (H : Plane → ℝ) (ηw : ℝ → ℝ) (t : ℝ) (ht : 1 ≤ t) (p : Space) :
    shear H ηw t p = shear H ηw 1 p := by
  ext i
  fin_cases i <;> simp [shear,fiber,Real.smoothTransition.one_of_one_le ht]

@[simp] theorem inverse_halfspace (H : Plane → ℝ) (ηw : ℝ → ℝ) (t : ℝ) (p : Space) :
    (0 ≤ inverse H ηw t p 1) ↔ (0 ≤ p 1) := Iff.rfl

private theorem image_eq_of_invariant_support (f : Space → Space) (B T : Set Space)
    (hB : f '' B = B) (hoff : ∀ p ∉ B, f p = p) (hBT : B ⊆ T) : f '' T = T := by
  apply Subset.antisymm
  · rintro p ⟨q,hq,rfl⟩
    by_cases hb : q ∈ B
    · exact hBT (hB ▸ ⟨q,hb,rfl⟩)
    · simpa only [hoff q hb] using hq
  · intro p hp
    by_cases hb : p ∈ B
    · obtain ⟨q,hq,he⟩ := (show p ∈ f '' B from hB.symm ▸ hb)
      exact ⟨q,hBT hq,he⟩
    · exact ⟨p,hp,hoff p hb⟩

/-- Any actual container of the invariant support box is itself invariant. -/
theorem Realization.container_invariant (h : Plane → ℝ) (c l r d η W : ℝ)
    (D : Realization h c l r d η W) (t : ℝ) (T : Set Space)
    (hBT : box D.yL D.yR D.R W ⊆ T) :
    shear D.H D.ηw t '' T = T ∧ inverse D.H D.ηw t '' T = T :=
  ⟨image_eq_of_invariant_support _ _ _ (D.box_forward t) (fun p hp => (D.off_box t p hp).1) hBT,
    image_eq_of_invariant_support _ _ _ (D.box_inverse t) (fun p hp => (D.off_box t p hp).2) hBT⟩
end KnotHolonomy.Geometry.SupportedGraphShear





