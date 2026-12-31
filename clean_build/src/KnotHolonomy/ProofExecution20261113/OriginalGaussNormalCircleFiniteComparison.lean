import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Set MeasureTheory
open scoped Topology InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "E" => EuclideanSpace ℝ (Fin 3)

namespace KnotHolonomy.ProofExecution20261113.OriginalGaussNormalCircleFiniteComparison

local instance : Fact (Module.finrank ℝ E = 3) := ⟨by simp⟩

/-- Original ordered ambient determinant: rows are position difference,
knot velocity, then normal-circle velocity. -/
def volume3 (u v w : E) : ℝ := Matrix.det (fun i j : Fin 3 => ![u j,v j,w j] i)

/-- Original two-clock density, with the subtraction order used in the
physical Gauss kernel. -/
def density (a b : ℝ → E) (s t : ℝ) : ℝ :=
  (‖b t - a s‖⁻¹)^3 * volume3 (a s - b t) (deriv a s) (deriv b t)

private theorem volume3_le (u v w : E) : |volume3 u v w| ≤ ‖u‖ * ‖v‖ * ‖w‖ := by
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  have h := B.toBasis.orientation.abs_volumeForm_apply_le ![u,v,w]
  rw [B.toBasis.orientation.volumeForm_robust B rfl, Module.Basis.det_apply] at h
  change |Matrix.det (Matrix.transpose (fun i j : Fin 3 => ![u j,v j,w j] i))| ≤ _ at h
  rw [Matrix.det_transpose, Fin.prod_univ_three] at h
  exact h

private theorem volume3_sub (x x₀ v v₀ w : E) :
    volume3 x v w - volume3 x₀ v₀ w =
      volume3 (x - x₀) v w + volume3 x₀ (v - v₀) w := by
  unfold volume3
  rw [Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three]
  simp
  ring

private theorem volume3_principal (T n w : E) (y L r : ℝ)
    (h : volume3 (-n) T w = 1) :
    volume3 (y • T - r • n) (L • T) (r • w) = L * r^2 := by
  calc
    _ = L * r^2 * volume3 (-n) T w := by
      unfold volume3
      rw [Matrix.det_fin_three, Matrix.det_fin_three]
      simp
      ring
    _ = _ := by rw [h, mul_one]

private theorem tangent_distance (T n : E) (y r : ℝ) (hr : 0 ≤ r)
    (hT : ‖T‖ = 1) (hn : ‖n‖ = 1) (ho : ⟪T,n⟫_ℝ = 0) :
    (r + |y|) * (2/3) ≤ ‖y • T - r • n‖ := by
  have hx : ‖y • T - r • n‖ ^ 2 = y^2 + r^2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, hT, hn,
      real_inner_smul_left, real_inner_smul_right, ho]
    simp only [Real.norm_eq_abs, mul_one, mul_zero, sub_zero, sq_abs]
  have ha : 0 ≤ (r+|y|) * (2/3) := by positivity
  have hq : ((r+|y|) * (2/3))^2 ≤ y^2+r^2 := by
    nlinarith [sq_nonneg (r-|y|), sq_abs y]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rwa [hx]

private theorem local_geometry (a v T n w : E) (s L r ε : ℝ)
    (hL : 0 < L) (hr : 0 < r) (he : 0 ≤ ε) (hemax : ε ≤ 1/6)
    (hT : ‖T‖ = 1) (hn : ‖n‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪T,n⟫_ℝ = 0)
    (hV : volume3 (-n) T w = 1)
    (ha : ‖a - (L*s) • T‖ ≤ ε * L * |s|)
    (hv : ‖v - L • T‖ ≤ ε * L) :
    (r + L*|s|)/2 ≤ ‖r • n - a‖ ∧
    (L*|s| ≤ r → ‖r • n - a‖ ≤ 3*r) ∧
    |volume3 (a-r • n) v (r • w) - L*r^2| ≤
      3*ε*L*r*(r+L*|s|) := by
  let x : E := a-r • n
  let q : E := (L*s) • T-r • n
  have hLA : 0 ≤ L*|s| := by positivity
  have hcongr : x - q = a-(L*s) • T := by dsimp [x,q]; abel
  have hNx : ‖r • n - a‖ = ‖x‖ := norm_sub_rev _ _
  have hq₁ : ‖q‖ ≤ L*|s|+r := by
    dsimp [q]
    apply (norm_sub_le _ _).trans
    simp [norm_smul,hT,hn,abs_of_pos hL,abs_of_pos hr]
  have hq₂ := tangent_distance T n (L*s) r hr.le hT hn ho
  rw [abs_mul, abs_of_pos hL] at hq₂
  have hεL : ε*L*|s| = ε*(L*|s|) := by ring
  have hε : ε*(L*|s|) ≤ (1/6)*(L*|s|) := by gcongr
  have hΔ := norm_sub_norm_le q x
  rw [norm_sub_rev q x,hcongr] at hΔ
  have hLo : (r+L*|s|)/2 ≤ ‖x‖ := by
    change _ ≤ ‖q‖ at hq₂
    rw [hεL] at ha
    linarith
  have hHi (hs : L*|s| ≤ r) : ‖x‖ ≤ 3*r := by
    have hx : ‖x‖ ≤ ‖x-q‖+‖q‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x-q) q
    rw [hcongr] at hx
    rw [hεL] at ha
    linarith
  have hv' : ‖v‖ ≤ (1 + ε)*L := by
    have hv₀ := norm_add_le (v-L • T) (L • T)
    rw [sub_add_cancel, norm_smul, hT, mul_one, Real.norm_eq_abs, abs_of_pos hL] at hv₀
    nlinarith
  have hw' : ‖r • w‖ = r := by simp [norm_smul,hw,abs_of_pos hr]
  have hV₀ := volume3_principal T n w (L*s) L r hV
  refine ⟨hNx ▸ hLo, fun hs => hNx ▸ hHi hs, ?_⟩
  change |volume3 x v (r • w) - L*r^2| ≤ _
  rw [← hV₀, volume3_sub]
  calc
    _ ≤ |volume3 (x-q) v (r • w)| + |volume3 q (v-L • T) (r • w)| := abs_add_le _ _
    _ ≤ (ε*L*|s|)*((1+ε)*L)*r+(L*|s|+r)*(ε*L)*r := by
      have h1 := volume3_le (x-q) v (r • w)
      have h2 := volume3_le q (v-L • T) (r • w)
      rw [hw'] at h1 h2
      apply add_le_add
      · apply h1.trans
        rw [hcongr]
        gcongr
      · apply h2.trans
        gcongr
    _ ≤ _ := by
      have hcoef : (1+ε)*L ≤ 2*L := by nlinarith
      have haux : (ε*L*|s|)*(2*L)*r ≤
          (ε*L)*(2*(L*|s|))*r := by ring_nf; rfl
      calc
        _ ≤ (ε*L*|s|)*(2*L)*r + (L*|s|+r)*(ε*L)*r := by gcongr
        _ ≤ _ := by
          have haux' : 0 ≤ (ε*L)*r*r := by positivity
          linear_combination haux + 2*haux'

private def profile (L r s : ℝ) : ℝ := L*r/(r+L*|s|)^2

private theorem profile_integral (L r a : ℝ) (hL : 0 < L) (hr : 0 < r) (ha : 0 ≤ a) :
    (∫ s in (-a)..a, profile L r s) ≤ 2 := by
  let F : ℝ → ℝ := fun s => -(r/(r+L*s))
  let G : ℝ → ℝ := fun s => r/(r-L*s)
  have hp : Continuous (profile L r) := by
    unfold profile
    apply continuous_const.div₀ (by fun_prop)
    intro s
    positivity
  have hf (s : ℝ) (hs : s ∈ Icc 0 a) : HasDerivAt F (profile L r s) s := by
    have hd : 0 < r+L*s := by have := hs.1; positivity
    have h := ((hasDerivAt_const s r).div
      ((hasDerivAt_const s r).add ((hasDerivAt_id s).const_mul L)) hd.ne').neg
    change HasDerivAt F (-((0*(r+L*s)-r*(0+L*1))/(r+L*s)^2)) s at h
    convert h using 1
    simp [profile, abs_of_nonneg hs.1, mul_comm, neg_div]
  have hg (s : ℝ) (hs : s ∈ Icc (-a) 0) : HasDerivAt G (profile L r s) s := by
    have hd : 0 < r-L*s := by
      have hh := mul_nonpos_of_nonneg_of_nonpos hL.le hs.2
      linarith
    have h := (hasDerivAt_const s r).div
      ((hasDerivAt_const s r).sub ((hasDerivAt_id s).const_mul L)) hd.ne'
    change HasDerivAt G ((0*(r-L*s)-r*(0-L*1))/(r-L*s)^2) s at h
    rw [show r-L*s = r+L*(-s) by ring] at h
    convert h using 1
    simp [profile, abs_of_nonpos hs.2, mul_comm]
  have hn : -a ≤ 0 := by linarith
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hf s (by simpa only [uIcc_of_le ha] using hs))
    (hp.intervalIntegrable 0 a)
  have hG := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hg s (by simpa only [uIcc_of_le hn] using hs))
    (hp.intervalIntegrable (-a) 0)
  have hneg : F a ≤ 0 := by
    dsimp [F]
    have : 0 ≤ r/(r+L*a) := by positivity
    linarith
  have hpos : 0 ≤ G (-a) := by
    dsimp [G]
    rw [mul_neg, sub_neg_eq_add]
    positivity
  have h00 : F 0 = -1 := by simp [F,hr.ne']
  have h01 : G 0 = 1 := by simp [G,hr.ne']
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hp.intervalIntegrable (-a) 0) (hp.intervalIntegrable 0 a), hG, hF, h00, h01]
  linarith


private theorem eps_bounds : 0 ≤ (1 / 100000 : ℝ) ∧ (1 / 100000 : ℝ) ≤ 1/6 := by norm_num

private theorem volume3_continuous {X : Type*} [TopologicalSpace X]
    {u v w : X → E} (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun x => volume3 (u x) (v x) (w x)) := by
  have hEq (x : X) : volume3 (u x) (v x) (w x) =
      u x 0 * v x 1 * w x 2 - u x 0 * v x 2 * w x 1 -
      u x 1 * v x 0 * w x 2 + u x 1 * v x 2 * w x 0 +
      u x 2 * v x 0 * w x 1 - u x 2 * v x 1 * w x 0 :=
    Matrix.det_fin_three (fun i j : Fin 3 => ![u x j, v x j, w x j] i)
  simp_rw [hEq]
  have hU (i : Fin 3) : Continuous (fun x => u x i) := (EuclideanSpace.proj i).continuous.comp hu
  have hV (i : Fin 3) : Continuous (fun x => v x i) := (EuclideanSpace.proj i).continuous.comp hv
  have hW (i : Fin 3) : Continuous (fun x => w x i) := (EuclideanSpace.proj i).continuous.comp hw
  fun_prop

private theorem density_continuousOn (a b : ℝ → E) (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) (S : Set (ℝ × ℝ))
    (hd : ∀ p ∈ S, b p.2 ≠ a p.1) :
    ContinuousOn (fun p : ℝ × ℝ => density a b p.1 p.2) S := by
  have hD : Continuous (fun p : ℝ × ℝ => b p.2 - a p.1) :=
    (hb.continuous.comp continuous_snd).sub (ha.continuous.comp continuous_fst)
  have hN := (hD.norm.continuousOn.inv₀ (fun p hp =>
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hd p hp)))).pow 3
  have hV := volume3_continuous
    ((ha.continuous.comp continuous_fst).sub (hb.continuous.comp continuous_snd))
    (ha.continuous_deriv_one.comp continuous_fst) (hb.continuous_deriv_one.comp continuous_snd)
  exact hN.mul hV.continuousOn

private theorem slice_local (a : ℝ → E) (n w T : E) (L r δ : ℝ)
    (hL : 0 < L) (hr : 0 < r) (hδ : r/L ≤ δ)
    (hT : ‖T‖ = 1) (hn : ‖n‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪T,n⟫_ℝ = 0)
    (hV : volume3 (-n) T w = 1)
    (ha : ContDiff ℝ 1 a)
    (hpos : ∀ s ∈ Icc (-δ) δ, ‖a s-(L*s) • T‖ ≤ (1/100000)*L*|s|)
    (hvel : ∀ s ∈ Icc (-δ) δ, ‖deriv a s-L • T‖ ≤ (1/100000)*L) :
    2/27-48/100000 ≤
      ∫ s in (-δ)..δ, (‖r • n-a s‖⁻¹)^3 * volume3 (a s-r • n) (deriv a s) (r • w) := by
  let A := Icc (-δ) δ
  let H : ℝ → ℝ := fun s => (‖r • n-a s‖⁻¹)^3 * (L*r^2)
  let D : ℝ → ℝ := fun s => (‖r • n-a s‖⁻¹)^3 * volume3 (a s-r • n) (deriv a s) (r • w)
  let P : ℝ → ℝ := fun s => (24/100000)*profile L r s
  have ht := div_pos hr hL
  have hδ' : 0 < δ := lt_of_lt_of_le ht hδ
  have haI : -δ ≤ δ := by linarith
  have bound (s : ℝ) (hs : s ∈ A) := local_geometry (a s) (deriv a s) T n w s L r
    (1/100000) hL hr eps_bounds.1 eps_bounds.2 hT hn hw ho hV (hpos s hs) (hvel s hs)
  have hSep (s : ℝ) (hs : s ∈ A) : 0 < ‖r • n-a s‖ :=
    lt_of_lt_of_le (by positivity) (bound s hs).1
  have hfactor : ContinuousOn (fun s => (‖r • n-a s‖⁻¹)^3) A :=
    (((continuous_const.sub ha.continuous).norm.continuousOn).inv₀
      (fun s hs => (hSep s hs).ne')).pow 3
  have hH : ContinuousOn H A := hfactor.mul continuousOn_const
  have hD : ContinuousOn D A := hfactor.mul (volume3_continuous
    (ha.continuous.sub continuous_const) ha.continuous_deriv_one continuous_const).continuousOn
  have hP : Continuous P := by
    unfold P profile
    exact continuous_const.mul (continuous_const.div₀ (by fun_prop) (by intro s; positivity))
  have hPbound : (∫ s in (-δ)..δ, P s) ≤ 48/100000 := by
    change (∫ s in (-δ)..δ, (24/100000)*profile L r s) ≤ _
    rw [intervalIntegral.integral_const_mul]
    have hp := profile_integral L r δ hL hr hδ'.le
    linarith
  have main_nonneg (s : ℝ) : 0 ≤ H s := by dsimp [H]; positivity
  have main_central (s : ℝ) (hs : s ∈ Icc (-(r/L)) (r/L)) : L/(27*r) ≤ H s := by
    have hs' : |s| ≤ r/L := abs_le.mpr hs
    have hsl : L*|s| ≤ r := by
      have := mul_le_mul_of_nonneg_left hs' hL.le
      rwa [mul_div_cancel₀ r hL.ne'] at this
    have hsa : s ∈ A := ⟨by linarith [hs.1],hs.2.trans hδ⟩
    have hI := inv_anti₀ (hSep s hsa) ((bound s hsa).2.1 hsl)
    calc
      _ = ((3*r)⁻¹)^3*(L*r^2) := by field_simp; ring
      _ ≤ H s := by dsimp [H]; gcongr
  have hCentral : - (r/L) ≤ r/L := by linarith
  have hHA := hH.intervalIntegrable_of_Icc (μ := volume) haI
  have hMass : 2/27 ≤ ∫ s in (-δ)..δ, H s := by
    calc
      _ = ∫ _s in (-(r/L))..(r/L), L/(27*r) := by
        rw [intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        field_simp; ring
      _ ≤ ∫ s in (-(r/L))..(r/L), H s :=
        intervalIntegral.integral_mono_on hCentral
          (continuous_const.intervalIntegrable _ _)
          ((hH.mono (Icc_subset_Icc (by linarith) hδ)).intervalIntegrable_of_Icc hCentral)
          main_central
      _ ≤ _ := intervalIntegral.integral_mono_interval (by linarith) hCentral hδ
        (Filter.Eventually.of_forall main_nonneg) hHA
  have herr (s : ℝ) (hs : s ∈ A) : H s - P s ≤ D s := by
    let z := r+L*|s|
    let k := (‖r • n - a s‖⁻¹)^3
    have hz : 0 < z := by dsimp [z]; positivity
    have hk : k ≤ ((z/2)⁻¹)^3 := by
      have h := inv_anti₀ (half_pos hz) (bound s hs).1
      dsimp [k]
      gcongr
    have hW : |D s - H s| ≤ P s := by
      change |k * volume3 _ _ _ - k*(L*r^2)| ≤ _
      rw [← mul_sub,abs_mul,abs_of_nonneg (by dsimp [k]; positivity)]
      calc
        _ ≤ ((z/2)⁻¹)^3 * (3*(1/100000)*L*r*z) :=
          mul_le_mul hk (bound s hs).2.2 (abs_nonneg _) (by positivity)
        _ = P s := by
          change _ = (24/100000)*(L*r/z^2)
          field_simp; ring
    have h := (abs_le.mp hW).1
    linarith
  have hcomp := intervalIntegral.integral_mono_on haI
    (hHA.sub (hP.intervalIntegrable _ _)) (hD.intervalIntegrable_of_Icc (μ := volume) haI) herr
  rw [intervalIntegral.integral_sub hHA (hP.intervalIntegrable _ _)] at hcomp
  linarith

private theorem remote_bound (a v n w : E) (r d B : ℝ)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hrd : r ≤ d/2) (hd : 0 < d)
    (hn : ‖n‖ = 1) (hw : ‖w‖ = 1) (ha₁ : d ≤ ‖a‖)
    (ha₂ : ‖a‖ ≤ B) (hv : ‖v‖ ≤ B) :
    0 < ‖r • n-a‖ ∧
    |(‖r • n-a‖⁻¹)^3 * volume3 (a-r • n) v (r • w)| ≤
      ((d/2)⁻¹)^3*(B+1)*B*r := by
  have hn' : ‖r • n‖ = r := by simp [norm_smul, hn, abs_of_pos hr]
  have hw' : ‖r • w‖ = r := by simp [norm_smul, hw, abs_of_pos hr]
  have ha' : ‖a-r • n‖ ≤ B+1 := by
    have h := norm_sub_le a (r • n)
    rw [hn'] at h
    linarith
  have hl : d/2 ≤ ‖r • n-a‖ := by
    have h := norm_sub_norm_le a (r • n)
    rw [norm_sub_rev,hn'] at h
    linarith
  refine ⟨(half_pos hd).trans_le hl,?_⟩
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hk := inv_anti₀ (half_pos hd) hl
  have hvol := volume3_le (a-r • n) v (r • w)
  rw [hw'] at hvol
  calc
    _ ≤ ((d/2)⁻¹)^3*((B+1)*B*r) := by
      gcongr
      have hB : 0 ≤ B := (norm_nonneg v).trans hv
      exact hvol.trans (by gcongr)
    _ = _ := by ring

private theorem combine_three_intervals (f : ℝ → ℝ) (δ c : ℝ)
    (hδ : 0 ≤ δ) (hδπ : δ ≤ Real.pi) (hc : 0 ≤ c)
    (hsize : 2*Real.pi*c ≤ 1/108)
    (hf : ContinuousOn f (Icc (-Real.pi) Real.pi))
    (hloc : 2/27 - 48/100000 ≤ ∫ x in (-δ)..δ, f x)
    (hr : ∀ x ∈ Icc (-Real.pi) Real.pi, δ ≤ |x| → -c ≤ f x) :
    1/27 ≤ ∫ x in (-Real.pi)..Real.pi, f x := by
  have h₁ : -Real.pi ≤ -δ := neg_le_neg hδπ
  have h₂ : -δ ≤ δ := by linarith
  have hf₁ : ContinuousOn f (Icc (-Real.pi) (-δ)) :=
    hf.mono (Icc_subset_Icc le_rfl (by linarith [Real.pi_pos]))
  have hf₂ : ContinuousOn f (Icc (-δ) δ) := hf.mono (Icc_subset_Icc h₁ hδπ)
  have hf₃ : ContinuousOn f (Icc δ Real.pi) :=
    hf.mono (Icc_subset_Icc (by linarith [Real.pi_pos]) le_rfl)
  have hi₁ := hf₁.intervalIntegrable_of_Icc (μ := volume) h₁
  have hi₂ := hf₂.intervalIntegrable_of_Icc (μ := volume) h₂
  have hi₃ := hf₃.intervalIntegrable_of_Icc (μ := volume) hδπ
  have hp₁ (x : ℝ) (hx : x ∈ Icc (-Real.pi) (-δ)) : -c ≤ f x :=
    hr x ⟨hx.1,by linarith [hx.2,Real.pi_pos]⟩ (by linarith [hx.2,neg_le_abs x])
  have hp₃ (x : ℝ) (hx : x ∈ Icc δ Real.pi) : -c ≤ f x :=
    hr x ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩ (hx.1.trans (le_abs_self _))
  have hleft := intervalIntegral.integral_mono_on h₁ (continuous_const.intervalIntegrable _ _) hi₁ hp₁
  have hright := intervalIntegral.integral_mono_on hδπ (continuous_const.intervalIntegrable _ _) hi₃ hp₃
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hleft hright
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi₁.trans hi₂) hi₃,
    ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  nlinarith [mul_nonneg hδ hc]

/-- Finite comparison for the actual ordered density, with the original
clock unscaled. Both tails are counted on the same centered full clock. -/
theorem actual_normal_circle_finite_comparison :
  ∀ (a b N W : ℝ → E) (T : E) (L r δ d B : ℝ)
    (_hL : 0 < L) (_hr : 0 < r) (_hr₁ : r ≤ 1) (_hδ : r/L ≤ δ) (_hδπ : δ ≤ Real.pi)
    (_hd : 0 < d) (_hrd : r ≤ d/2) (_hB : 0 ≤ B)
    (_hrsmall : (2*Real.pi)*((d/2)⁻¹)^3*(B+1)*B*r ≤ 1/108)
    (_hT : ‖T‖ = 1) (_ha : ContDiff ℝ 1 a) (_hb : ContDiff ℝ 1 b)
    (_hnorm : ∀ t, ‖N t‖ = 1 ∧ ‖W t‖ = 1 ∧ ⟪T,N t⟫_ℝ = 0 ∧
      Matrix.det (fun i j : Fin 3 => ![(-N t) j,T j,W t j] i) = 1)
    (_hbval : ∀ t, b t = r • N t) (_hbder : ∀ t, deriv b t = r • W t)
    (_hpos : ∀ s ∈ Icc (-δ) δ, ‖a s-(L*s) • T‖ ≤ (1/100000)*L*|s|)
    (_hvel : ∀ s ∈ Icc (-δ) δ, ‖deriv a s-L • T‖ ≤ (1/100000)*L)
    (_hremote : ∀ s ∈ Icc (-Real.pi) Real.pi, δ ≤ |s| →
      d ≤ ‖a s‖ ∧ ‖a s‖ ≤ B ∧ ‖deriv a s‖ ≤ B),
    (∀ s ∈ Icc (-Real.pi) Real.pi, ∀ t, b t ≠ a s) ∧
    1/54 ≤ (4*Real.pi)⁻¹ *
      ∫ p : ℝ × ℝ in Icc (-Real.pi) Real.pi ×ˢ Icc 0 (2*Real.pi),
        (‖b p.2 - a p.1‖⁻¹)^3 *
        Matrix.det (fun i j : Fin 3 =>
          ![(a p.1 - b p.2) j,deriv a p.1 j,deriv b p.2 j] i) := by
  intro a b N W T L r δ d B _hL _hr _hr₁ _hδ _hδπ _hd _hrd _hB _hrsmall _hT _ha _hb
    _hnorm _hbval _hbder _hpos _hvel _hremote
  change ∀ t, ‖N t‖ = 1 ∧ ‖W t‖ = 1 ∧ ⟪T,N t⟫_ℝ = 0 ∧
    volume3 (-N t) T (W t) = 1 at _hnorm
  change (∀ s ∈ Icc (-Real.pi) Real.pi, ∀ t, b t ≠ a s) ∧
    1/54 ≤ (4*Real.pi)⁻¹ *
      ∫ p : ℝ × ℝ in Icc (-Real.pi) Real.pi ×ˢ Icc 0 (2*Real.pi), density a b p.1 p.2
  let P := Icc (-Real.pi) Real.pi
  let Q := Icc 0 (2*Real.pi)
  let g : ℝ × ℝ → ℝ := fun p => density a b p.1 p.2
  let c := ((d/2)⁻¹)^3*(B+1)*B*r
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hd0 : 0 < δ := (div_pos _hr _hL).trans_le _hδ
  have hR (s : ℝ) (hs : s ∈ P) (hds : δ ≤ |s|) (t : ℝ) :=
    remote_bound (a s) (deriv a s) (N t) (W t) r d B
      _hr _hr₁ _hrd _hd (_hnorm t).1 (_hnorm t).2.1 (_hremote s hs hds).1
      (_hremote s hs hds).2.1 (_hremote s hs hds).2.2
  have hsep (s : ℝ) (hs : s ∈ P) (t : ℝ) : b t ≠ a s := by
    rw [← sub_ne_zero, ← norm_ne_zero_iff, _hbval]
    by_cases hs' : δ ≤ |s|
    · exact (hR s hs hs' t).1.ne'
    · have hsδ : s ∈ Icc (-δ) δ := abs_le.mp (le_of_not_ge hs')
      have h := local_geometry (a s) (deriv a s) T (N t) (W t) s L r (1/100000)
        _hL _hr eps_bounds.1 eps_bounds.2 _hT (_hnorm t).1 (_hnorm t).2.1
        (_hnorm t).2.2.1 (_hnorm t).2.2.2 (_hpos s hsδ) (_hvel s hsδ)
      exact ((show 0 < (r+L*|s|)/2 by positivity).trans_le h.1).ne'
  have hg : ContinuousOn g (P ×ˢ (univ : Set ℝ)) := density_continuousOn a b _ha _hb _
    (fun p hp => hsep p.1 hp.1 p.2)
  have hslice (t : ℝ) : 1/27 ≤ ∫ s in (-Real.pi)..Real.pi, density a b s t := by
    let line : ℝ → ℝ × ℝ := fun s => (s,t)
    have hline : Continuous line := continuous_id.prodMk continuous_const
    have hmap : MapsTo line P (P ×ˢ (univ : Set ℝ)) :=
      fun _ hs => ⟨hs,mem_univ _⟩
    have hcomp : ContinuousOn (g ∘ line) P := hg.comp hline.continuousOn hmap
    have hi : ContinuousOn (fun s => density a b s t) P := hcomp
    have hlo (s : ℝ) (hs : s ∈ P) (hs' : δ ≤ |s|) : -c ≤ density a b s t := by
      have h := (hR s hs hs' t).2
      unfold density
      rw [_hbval, _hbder]
      exact (abs_le.mp h).1
    have hLoc := slice_local a (N t) (W t) T L r δ _hL _hr _hδ _hT (_hnorm t).1
      (_hnorm t).2.1 (_hnorm t).2.2.1 (_hnorm t).2.2.2 _ha _hpos _hvel
    have hLoc' : 2/27-48/100000 ≤ ∫ s in (-δ)..δ, density a b s t := by
      simpa only [density,_hbval,_hbder] using hLoc
    have hC : 2*Real.pi*c ≤ 1/108 := by
      calc
        _ = (2*Real.pi)*((d/2)⁻¹)^3*(B+1)*B*r := by dsimp [c]; ring
        _ ≤ _ := _hrsmall
    exact combine_three_intervals _ δ c hd0.le _hδπ hc0 hC hi hLoc' hlo
  have hgi : Integrable g ((volume.restrict P).prod (volume.restrict Q)) := by
    have h := (hg.mono (Set.prod_mono_right (subset_univ Q))).integrableOn_compact (μ := volume)
      (isCompact_Icc.prod isCompact_Icc)
    simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod, IntegrableOn] using h
  have hF : (∫ p : ℝ × ℝ in P ×ˢ Q, g p) = ∫ t in Q, ∫ s in P, g (s,t) := by
    simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod] using integral_prod_symm g hgi
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hpiT := Real.two_pi_pos
  have hslice' (t : ℝ) : 1/27 ≤ ∫ s in P, g (s,t) := by
    simpa only [g,P,intervalIntegral.integral_of_le hpi,integral_Icc_eq_integral_Ioc] using hslice t
  have hOuter := integral_mono
    (integrable_const (μ := volume.restrict Q) (1/27 : ℝ)) hgi.integral_prod_right
    hslice'
  have hOuter' : (2*Real.pi)/27 ≤ ∫ t in Q, ∫ s in P, g (s,t) := by
    simpa [Q, MeasureTheory.integral_const, Real.volume_Icc, ENNReal.toReal_ofReal hpiT.le,
      smul_eq_mul, div_eq_mul_inv, max_eq_left hpiT.le] using hOuter
  refine ⟨hsep,?_⟩
  rw [show (∫ p : ℝ × ℝ in P ×ˢ Q, density a b p.1 p.2) =
    (∫ p : ℝ × ℝ in P ×ˢ Q, g p) by rfl, hF]
  have hI : (1/54 : ℝ) = (4*Real.pi)⁻¹ * ((2*Real.pi)/27) := by
    field_simp [Real.pi_ne_zero]; ring
  rw [hI]
  exact mul_le_mul_of_nonneg_left hOuter' (by positivity)

end KnotHolonomy.ProofExecution20261113.OriginalGaussNormalCircleFiniteComparison






