import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereNormalCollarHasActualMetricAndJacobian

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalReflectedNormalFactorsActOnTheActualWeakJet

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B980:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_3a80de547194_B980_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev n : Fin 4 := 3
private abbrev m : Measure E := volume
private abbrev ball (r : ℝ) := Metric.ball (0 : E) r
private abbrev closedBall (r : ℝ) := Metric.closedBall (0 : E) r
private abbrev μ (r : ℝ) := m.restrict (ball r)
private abbrev d (u : E → ℝ) (i : Fin 4) (x : E) := fderiv ℝ u x (b i)
private def t (x : E) := inner ℝ x (b n)
private def sg (s : ℝ) := if 0 < s then (1 : ℝ) else if s < 0 then -1 else 0
private abbrev coordinate : E →L[ℝ] ℝ := innerSL ℝ (b n)

private theorem t_read (x : E) : coordinate x = t x := by
  change inner ℝ (b n) x = inner ℝ x (b n)
  exact real_inner_comm x (b n)

private theorem t_deriv (x : E) : HasFDerivAt t coordinate x := by
  have he : t = coordinate := funext fun y => (t_read y).symm
  rw [he]
  exact coordinate.hasFDerivAt

private theorem t_smooth : ContDiff ℝ ∞ t := by
  have he : t = coordinate := funext fun y => (t_read y).symm
  rw [he]
  exact coordinate.contDiff

private theorem basis_unit (i : Fin 4) : ‖b i‖ = 1 := by
  change ‖PiLp.single (β := fun _ : Fin 4 => ℝ) 2 i (1 : ℝ)‖ = 1
  rw [PiLp.norm_single,norm_one]

private theorem normal_entry (i : Fin 4) : |inner ℝ (b i) (b n)| ≤ 1 := by
  simpa only [basis_unit,one_mul] using abs_real_inner_le_norm (b i) (b n)

private theorem normal_coordinate_bound {r : ℝ} {x : E} (hx : x ∈ closedBall r) :
    |t x| ≤ r := by
  have h := abs_real_inner_le_norm x (b n)
  rw [basis_unit,mul_one] at h
  exact h.trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using hx)

private abbrev eps (l : ℕ) : ℝ := 1 / ((l : ℝ)+1)

private theorem eps_pos (l : ℕ) : 0 < eps l := by unfold eps; positivity

private theorem eps_le_one (l : ℕ) : eps l ≤ 1 := by
  unfold eps
  exact (div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; linarith [Nat.cast_nonneg (α := ℝ) l])

private theorem eps_limit : Tendsto eps atTop (𝓝 0) := by
  change Tendsto (fun l : ℕ => 1 / ((l : ℝ)+1)) atTop (𝓝 0)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

private def radius (l : ℕ) (s : ℝ) : ℝ := Real.sqrt (s^2 + (eps l)^2)
private def slope (l : ℕ) (s : ℝ) : ℝ := s / radius l s
private def a (x : E) : ℝ := 1 - |t x|
private def aε (l : ℕ) (x : E) : ℝ := 1 - radius l (t x)

private theorem radius_pos (l : ℕ) (s : ℝ) : 0 < radius l s :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (eps_pos _) _))

private theorem radius_le (l : ℕ) (s : ℝ) : radius l s ≤ |s|+eps l := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (abs_nonneg _) (eps_pos _).le,?_⟩
  nlinarith [mul_nonneg (abs_nonneg s) (eps_pos l).le,sq_abs s]

private theorem abs_slope_le (l : ℕ) (s : ℝ) : |slope l s| ≤ 1 := by
  unfold slope
  rw [abs_div,abs_of_pos (radius_pos l s)]
  apply (div_le_iff₀ (radius_pos l s)).mpr
  rw [one_mul, radius, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private theorem radius_limit (s : ℝ) :
    Tendsto (fun l => radius l s) atTop (𝓝 |s|) := by
  have h : Tendsto (fun l => s^2+(eps l)^2) atTop (𝓝 (s^2+(0:ℝ)^2)) :=
    tendsto_const_nhds.add (eps_limit.pow 2)
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp h
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero,Real.sqrt_sq_eq_abs] at hh
  exact hh

private theorem slope_limit (s : ℝ) :
    Tendsto (fun l => slope l s) atTop (𝓝 (sg s)) := by
  by_cases h : s = 0
  · subst s
    simp only [slope, zero_div, sg, lt_irrefl, ite_false]
    exact tendsto_const_nhds
  · have hh : Tendsto (fun l => s / radius l s) atTop (𝓝 (s/|s|)) :=
      tendsto_const_nhds.div (radius_limit s) (abs_ne_zero.mpr h)
    have he : s / |s| = sg s := by
      rcases lt_or_gt_of_ne h with hn | hp
      · rw [sg,ite_eq_right (not_lt_of_ge hn.le),ite_eq_left hn,abs_of_neg hn,div_neg,div_self h]
      · rw [sg,ite_eq_left hp,abs_of_pos hp,div_self h]
    rw [he] at hh
    exact hh

private theorem aε_smooth (l : ℕ) : ContDiff ℝ ∞ (aε l) := by
  have hF : ContDiff ℝ ∞ (fun x => (t x)^2+(eps l)^2) := (t_smooth.pow 2).add contDiff_const
  have hS : ContDiff ℝ ∞ (fun x => Real.sqrt ((t x)^2+(eps l)^2)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact hF.contDiffAt.sqrt (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (eps_pos _) _)))
  exact contDiff_const.sub hS

private theorem aε_deriv (l : ℕ) (x : E) :
    HasFDerivAt (aε l) (-(slope l (t x)) • coordinate) x := by
  have hr : (t x)^2 + (eps l)^2 ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (eps_pos _) _))
  have hh := (((t_deriv x).pow 2).add_const ((eps l)^2)).sqrt hr
  have hd := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub hh
  apply hd.congr_fderiv
  ext y
  simp only [zero_sub,neg_apply,smul_apply,smul_eq_mul,nsmul_eq_mul,
    Nat.cast_ofNat, Nat.reduceSubDiff, pow_one]
  change -(1/(2*radius l (t x))*((2*t x)*coordinate y)) = -(t x / radius l (t x))*coordinate y
  field_simp [(radius_pos l (t x)).ne']

private theorem a_deriv {x : E} (hx : t x ≠ 0) :
    HasFDerivAt a (-(sg (t x)) • coordinate) x := by
  have ha : HasFDerivAt (fun y => |t y|) (sg (t x) • coordinate) x := by
    rcases lt_or_gt_of_ne hx with hn | hp
    · rw [sg,ite_eq_right (not_lt_of_ge hn.le),ite_eq_left hn]
      have hNeg : HasFDerivAt (fun y => |t y|) (-coordinate) x := by
        apply (t_deriv x).neg.congr_of_eventuallyEq
        filter_upwards [t_smooth.continuous.continuousAt.eventually (Iio_mem_nhds hn)] with y hy
        exact abs_of_neg hy
      apply hNeg.congr_fderiv
      ext y
      simp only [neg_apply,smul_apply,smul_eq_mul,neg_mul,one_mul]
    · rw [sg,ite_eq_left hp,one_smul]
      apply (t_deriv x).congr_of_eventuallyEq
      filter_upwards [t_smooth.continuous.continuousAt.eventually (Ioi_mem_nhds hp)] with y hy
      exact abs_of_pos hy
  have hd := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub ha
  rw [zero_sub, ← neg_smul] at hd
  exact hd

private def coefficient (q : ℕ) (u c : E → ℝ) (x : E) : ℝ := (u x)^q * c x

private def coefficientDeriv (q : ℕ) (u β c : E → ℝ) (i : Fin 4) (x : E) : ℝ :=
  (u x)^q * d c i x -
    (q : ℝ) * (u x)^(q-1) * β x * inner ℝ (b i) (b n) * c x

private theorem read_coefficient_deriv (q : ℕ) {u β c : E → ℝ} {x : E}
    (hu : HasFDerivAt u (-β x • coordinate) x) (hc : DifferentiableAt ℝ c x) (i : Fin 4) :
    d (coefficient q u c) i x = coefficientDeriv q u β c i x := by
  have hd := ((hu.pow q).mul hc.hasFDerivAt).fderiv
  have he := DFunLike.congr_fun hd (b i)
  change d (coefficient q u c) i x = _ at he
  rw [he]
  simp only [coefficientDeriv,d,add_apply,smul_apply,smul_eq_mul,nsmul_eq_mul,t_read,t]
  ring

private theorem extend_smooth_coefficient {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (c : E → ℝ) (hc : ContDiffOn ℝ ∞ c (ball R)) :
    ∃ c₀ : E → ℝ, ContDiff ℝ ∞ c₀ ∧ (∀ x ∈ ball r, c₀ =ᶠ[𝓝 x] c) := by
  let η : ContDiffBump (0 : E) := ⟨(r+R)/2,(r+3*R)/4,by linarith,by linarith⟩
  have hη := η.tsupport_eq
  have hSupp : tsupport (η : E → ℝ) ⊆ ball R := by
    rw [hη]
    exact Metric.closedBall_subset_ball (by dsimp only [η]; linarith)
  let c₀ := fun x => η x * c x
  refine ⟨c₀,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ ball R
    · exact η.contDiff.contDiffAt.mul (hc.contDiffAt (Metric.isOpen_ball.mem_nhds hx))
    · apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (η : E → ℝ)).isOpen_compl.mem_nhds
        (show x ∉ tsupport (η : E → ℝ) from fun h => hx (hSupp h))] with y hy
      change η y * c y = 0
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
  · intro x hx
    have hx' : x ∈ ball η.rIn := Metric.ball_subset_ball (by dsimp only [η]; linarith) hx
    filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
    change η y * c y = c y
    rw [η.one_of_mem_closedBall (Metric.ball_subset_closedBall hy),one_mul]

run_cmd recordBoundary "ACTUAL_SQRT_SIGNS_AND_SMOOTH_EXTENSION"

private def weak (r : ℝ) (u : E → ℝ) (g : Fin 4 → E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball r →
    ∀ i : Fin 4, (∫ x, g i x * φ x ∂(μ r)) = -(∫ x, u x * d φ i x ∂(μ r))

private theorem coefficient_limits (q : ℕ) (c : E → ℝ) (x : E) :
    Tendsto (fun l => coefficient q (aε l) c x) atTop (𝓝 (coefficient q a c x)) ∧
    ∀ i, Tendsto (fun l => coefficientDeriv q (aε l) (fun y => slope l (t y)) c i x) atTop
      (𝓝 (coefficientDeriv q a (fun y => sg (t y)) c i x)) := by
  have ha : Tendsto (fun l => aε l x) atTop (𝓝 (a x)) :=
    tendsto_const_nhds.sub (radius_limit (t x))
  have hβ := slope_limit (t x)
  exact ⟨(ha.pow q).mul tendsto_const_nhds,fun i =>
    ((ha.pow q).mul tendsto_const_nhds).sub
      ((((tendsto_const_nhds.mul (ha.pow (q-1))).mul hβ).mul tendsto_const_nhds).mul tendsto_const_nhds)⟩

private theorem coefficient_bounds {r : ℝ} (hr : 0 < r) (q : ℕ) {c : E → ℝ}
    (hc : ContDiff ℝ ∞ c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ l x, x ∈ ball r →
      |coefficient q (aε l) c x| ≤ C ∧
        ∀ i, |coefficientDeriv q (aε l) (fun y => slope l (t y)) c i x| ≤ C := by
  obtain ⟨C₀,hC₀⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn hc.continuous.continuousOn
  obtain ⟨C₁,hC₁⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn
    (hc.continuous_fderiv (by simp)).continuousOn
  let K := max 1 (max C₀ C₁)
  let P := r+2
  let Q : ℝ := (q : ℝ)*P^(q-1)*K
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  let C := 1+P^q*K+Q
  have hC : 1 ≤ C := by dsimp only [C]; nlinarith [mul_nonneg (pow_nonneg hP q) hK]
  refine ⟨C,hC,fun l x hx => ?_⟩
  have hxK := Metric.ball_subset_closedBall hx
  have habsC : |c x| ≤ K :=
    (hC₀ x hxK).trans ((le_max_left C₀ C₁).trans (le_max_right _ _))
  have habsD (i : Fin 4) : |d c i x| ≤ K := by
    change ‖fderiv ℝ c x (b i)‖ ≤ K
    calc
      _ ≤ ‖fderiv ℝ c x‖ * ‖b i‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by
        rw [basis_unit,mul_one]
        exact (hC₁ x hxK).trans ((le_max_right C₀ C₁).trans (le_max_right _ _))
  have ha : |aε l x| ≤ P := by
    have h := abs_sub_le (1 : ℝ) 0 (radius l (t x))
    rw [sub_zero,zero_sub,abs_neg,abs_one,abs_of_nonneg (radius_pos l (t x)).le] at h
    exact h.trans (by dsimp only [P]; linarith [radius_le l (t x),normal_coordinate_bound hxK,eps_le_one l])
  have hp (k : ℕ) : |(aε l x)^k| ≤ P^k := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ha _
  constructor
  · unfold coefficient
    rw [abs_mul]
    exact (mul_le_mul (hp q) habsC (abs_nonneg _) (pow_nonneg hP _)).trans
      (by dsimp only [C]; linarith)
  · intro i
    have h1 : |(aε l x)^q * d c i x| ≤ P^q*K := by
      rw [abs_mul]
      exact mul_le_mul (hp q) (habsD i) (abs_nonneg _) (pow_nonneg hP _)
    have h2 : |(q : ℝ)*(aε l x)^(q-1)*slope l (t x)*inner ℝ (b i) (b n)*c x| ≤ Q := by
      have hβ := abs_slope_le l (t x)
      have hEntry := normal_entry i
      rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg q)]
      calc
        _ ≤ (q : ℝ)*P^(q-1)*1*1*K := by gcongr; exact hp _
        _ = Q := by simp only [mul_one,Q]
    unfold coefficientDeriv
    have h := abs_sub_le ((aε l x)^q * d c i x) 0
      ((q : ℝ) * (aε l x)^(q-1) * slope l (t x) * inner ℝ (b i) (b n) * c x)
    rw [sub_zero,zero_sub,abs_neg] at h
    exact h.trans ((add_le_add h1 h2).trans (by dsimp only [C]; linarith))

private theorem weighted_test_limit {r : ℝ} {C : ℝ} (hC : 0 ≤ C)
    {f ψ : E → ℝ} (hf : Integrable f (μ r)) (hψ : Continuous ψ)
    (M : ℕ → E → ℝ) (M₀ : E → ℝ)
    (hM : ∀ l, AEStronglyMeasurable (M l) (μ r))
    (hB : ∀ l x, x ∈ ball r → |M l x| ≤ C)
    (hLim : ∀ x ∈ ball r, Tendsto (fun l => M l x) atTop (𝓝 (M₀ x))) :
    (∀ l, Integrable (fun x => f x * M l x * ψ x) (μ r)) ∧
    Integrable (fun x => f x * M₀ x * ψ x) (μ r) ∧
    Tendsto (fun l => ∫ x, f x * M l x * ψ x ∂(μ r)) atTop
      (𝓝 (∫ x, f x * M₀ x * ψ x ∂(μ r))) := by
  obtain ⟨J,hJ⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn hψ.continuousOn
  let J₀ := max 0 J
  have hAbs (x : E) (hx : x ∈ ball r) : |ψ x| ≤ J₀ :=
    (hJ x (Metric.ball_subset_closedBall hx)).trans (le_max_right _ _)
  have hAE : ∀ᵐ x ∂(μ r), x ∈ ball r := ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hMeas (D : E → ℝ) (hD : AEStronglyMeasurable D (μ r)) :
      AEStronglyMeasurable (fun x => f x * D x * ψ x) (μ r) :=
    (hf.aestronglyMeasurable.mul hD).mul hψ.aestronglyMeasurable
  have hL : AEStronglyMeasurable M₀ (μ r) :=
    aestronglyMeasurable_of_tendsto_ae atTop hM (hAE.mono hLim)
  let bound := fun x => ‖f x‖*(C*J₀)
  have hBoundI : Integrable bound (μ r) := hf.norm.mul_const _
  have hDom (D : E → ℝ) (hD : ∀ x ∈ ball r, |D x| ≤ C) :
      ∀ᵐ x ∂(μ r), ‖f x * D x * ψ x‖ ≤ bound x := by
    filter_upwards [hAE] with x hx
    rw [norm_mul,norm_mul,Real.norm_eq_abs (D x),Real.norm_eq_abs (ψ x)]
    change ‖f x‖ * |D x| * |ψ x| ≤ ‖f x‖ * (C*J₀)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hD x hx) (hAbs x hx) (abs_nonneg _) hC) (norm_nonneg _)
  have hB₀ (x : E) (hx : x ∈ ball r) : |M₀ x| ≤ C :=
    le_of_tendsto ((hLim x hx).abs) (Eventually.of_forall fun l => hB l x hx)
  refine ⟨fun l => hBoundI.mono' (hMeas _ (hM l)) (hDom _ (hB l)),
    hBoundI.mono' (hMeas _ hL) (hDom _ hB₀),?_⟩
  apply tendsto_integral_of_dominated_convergence bound (fun l => hMeas _ (hM l)) hBoundI
    (fun l => hDom _ (hB l))
  exact hAE.mono fun x hx => (tendsto_const_nhds.mul (hLim x hx)).mul tendsto_const_nhds

private theorem bounded_product_memLp {r : ℝ} {C : ℝ}
    {f D : E → ℝ} (hf : MemLp f 2 (μ r)) (hD : AEStronglyMeasurable D (μ r))
    (hB : ∀ x ∈ ball r, |D x| ≤ C) :
    MemLp (fun x => D x * f x) 2 (μ r) := by
  apply (hf.norm.const_mul C).mono' (hD.mul hf.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  change ‖D x*f x‖ ≤ C*‖f x‖
  rw [norm_mul,Real.norm_eq_abs (D x)]
  exact mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _)

run_cmd recordBoundary "ACTUAL_UNIFORM_COEFFICIENT_BOUNDS_AND_DOMINATED_LIMITS"

private theorem weak_product_of_approximants {r C : ℝ} (hC : 0 ≤ C)
    (Mn : ℕ → E → ℝ) (An : ℕ → Fin 4 → E → ℝ) (M : E → ℝ) (A : Fin 4 → E → ℝ)
    (hSmooth : ∀ l, ContDiff ℝ ∞ (Mn l))
    (hDeriv : ∀ l i x, d (Mn l) i x = An l i x)
    (hBound : ∀ l x, x ∈ ball r → |Mn l x| ≤ C ∧ ∀ i, |An l i x| ≤ C)
    (hLim : ∀ x ∈ ball r, Tendsto (fun l => Mn l x) atTop (𝓝 (M x)) ∧
      ∀ i, Tendsto (fun l => An l i x) atTop (𝓝 (A i x))) :
    (∀ x ∈ ball r, |M x| ≤ C ∧ ∀ i, |A i x| ≤ C) ∧
    ∀ (u : E → ℝ) (g : Fin 4 → E → ℝ),
      MemLp u 2 (μ r) → (∀ i, MemLp (g i) 2 (μ r)) → weak r u g →
      MemLp (fun x => M x*u x) 2 (μ r) ∧
      (∀ i, MemLp (fun x => M x*g i x+A i x*u x) 2 (μ r)) ∧
      weak r (fun x => M x*u x) (fun i x => M x*g i x+A i x*u x) := by
  let _ : IsFiniteMeasure (μ r) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hAE : ∀ᵐ x ∂(μ r), x ∈ ball r := ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hM (l : ℕ) : AEStronglyMeasurable (Mn l) (μ r) := (hSmooth l).continuous.aestronglyMeasurable
  have hA (l : ℕ) (i : Fin 4) : AEStronglyMeasurable (An l i) (μ r) := by
    rw [← funext (hDeriv l i)]
    exact (((hSmooth l).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have hM₀ : AEStronglyMeasurable M (μ r) :=
    aestronglyMeasurable_of_tendsto_ae atTop hM (hAE.mono fun x hx => (hLim x hx).1)
  have hA₀ (i : Fin 4) : AEStronglyMeasurable (A i) (μ r) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun l => hA l i) (hAE.mono fun x hx => (hLim x hx).2 i)
  have hBounds : ∀ x ∈ ball r, |M x| ≤ C ∧ ∀ i, |A i x| ≤ C := by
    intro x hx
    exact ⟨le_of_tendsto (hLim x hx).1.abs (Eventually.of_forall fun l => (hBound l x hx).1),
      fun i => le_of_tendsto ((hLim x hx).2 i).abs (Eventually.of_forall fun l => (hBound l x hx).2 i)⟩
  refine ⟨hBounds,?_⟩
  intro u g hu hg hw
  refine ⟨bounded_product_memLp hu hM₀ (fun x hx => (hBounds x hx).1),fun i =>
    (bounded_product_memLp (hg i) hM₀ (fun x hx => (hBounds x hx).1)).add
      (bounded_product_memLp hu (hA₀ i) (fun x hx => (hBounds x hx).2 i)),?_⟩
  intro φ hφ hK hS i
  have huI := hu.integrable (by norm_num)
  have hgI := (hg i).integrable (by norm_num)
  have hdC : Continuous (d φ i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨_,hI₁,hT₁⟩ := weighted_test_limit hC hgI hφ.continuous Mn M hM
    (fun l x hx => (hBound l x hx).1) (fun x hx => (hLim x hx).1)
  obtain ⟨hAll₂,_,hT₂⟩ := weighted_test_limit hC huI hdC Mn M hM
    (fun l x hx => (hBound l x hx).1) (fun x hx => (hLim x hx).1)
  obtain ⟨hAll₃,hI₃,hT₃⟩ := weighted_test_limit hC huI hφ.continuous (fun l => An l i) (A i)
    (fun l => hA l i) (fun l x hx => (hBound l x hx).2 i) (fun x hx => (hLim x hx).2 i)
  let I₁ := fun l => ∫ x, g i x * Mn l x * φ x ∂(μ r)
  let I₂ := fun l => ∫ x, u x * Mn l x * d φ i x ∂(μ r)
  let I₃ := fun l => ∫ x, u x * An l i x * φ x ∂(μ r)
  have hEq (l : ℕ) : I₁ l = -(I₂ l + I₃ l) := by
    let ψ := fun x => Mn l x * φ x
    have hψ : ContDiff ℝ ∞ ψ := (hSmooth l).mul hφ
    have hψK : HasCompactSupport ψ := hK.mul_left
    have hψS : tsupport ψ ⊆ ball r := tsupport_mul_subset_right.trans hS
    have hRead (x : E) : d ψ i x = Mn l x * d φ i x + An l i x * φ x := by
      change fderiv ℝ (fun y => Mn l y * φ y) x (b i) = _
      rw [fderiv_fun_mul ((hSmooth l).differentiable (by simp) x) (hφ.differentiable (by simp) x)]
      simp only [add_apply,smul_apply,smul_eq_mul]
      change Mn l x * d φ i x + φ x * d (Mn l) i x = _
      rw [hDeriv l i,mul_comm (φ x)]
    have h := hw ψ hψ hψK hψS i
    have hL : (fun x => g i x * ψ x) = fun x => g i x * Mn l x * φ x := by
      funext x
      exact (mul_assoc _ _ _).symm
    have hR : (fun x => u x * d ψ i x) =
        fun x => u x * Mn l x * d φ i x + u x * An l i x * φ x := by
      funext x
      rw [hRead]
      ring
    rw [hL,hR,integral_add (hAll₂ l) (hAll₃ l)] at h
    exact h
  have hTf : Tendsto (fun l => -(I₂ l + I₃ l)) atTop
      (𝓝 (-((∫ x, u x * M x * d φ i x ∂(μ r)) + (∫ x, u x * A i x * φ x ∂(μ r))))) :=
    (hT₂.add hT₃).neg
  rw [← funext hEq] at hTf
  have hLimit := tendsto_nhds_unique hT₁ hTf
  have hL : (fun x => (M x * g i x + A i x*u x)*φ x) =
      fun x => g i x * M x * φ x + u x * A i x * φ x := by
    funext x
    ring
  have hR : (fun x => (M x * u x)*d φ i x) = fun x => u x * M x * d φ i x := by
    funext x
    ring
  change (∫ x, (M x*g i x+A i x*u x)*φ x ∂(μ r)) = -(∫ x, (M x*u x)*d φ i x ∂(μ r))
  rw [hL,hR,integral_add hI₁ hI₃]
  linarith

run_cmd recordBoundary "ACTUAL_BOUNDED_WEAK_PRODUCT_LIMIT"

theorem the_reflected_normal_powers_have_their_exact_bounded_weak_product_rule :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (b i);
  let m : Measure E4 := volume;
  let W := fun (Ω : Set E4) (v : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ j : Fin 4, (∫ x : E4, g j x * φ x ∂(m.restrict Ω)) =
        -(∫ x : E4, v x * d φ j x ∂(m.restrict Ω));
  let n : Fin 4 := 3;
  let t := fun x : E4 => inner ℝ x (b n);
  let sg := fun x : ℝ => if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0;
  ∀ (r R : ℝ) (q : ℕ), 0 < r → r < R →
    let Ω := Metric.ball (0 : E4) r;
    let μ := m.restrict Ω;
    ∀ c : E4 → ℝ, ContDiffOn ℝ ∞ c (Metric.ball (0 : E4) R) →
      let a := fun x : E4 => 1 - |t x|;
      let M := fun x : E4 => a x ^ q * c x;
      let A := fun (i : Fin 4) (x : E4) =>
        a x ^ q * d c i x -
          (q : ℝ) * a x ^ (q-1) * sg (t x) * inner ℝ (b i) (b n) * c x;
      (∀ x ∈ Ω, t x ≠ 0 → ∀ i : Fin 4, d M i x = A i x) ∧
      ∃ C : ℝ, 1 ≤ C ∧
        (∀ x ∈ Ω, |M x| ≤ C ∧ ∀ i : Fin 4, |A i x| ≤ C) ∧
        ∀ (u : E4 → ℝ) (g : Fin 4 → E4 → ℝ),
          MemLp u 2 μ → (∀ i : Fin 4, MemLp (g i) 2 μ) → W Ω u g →
          (MemLp (fun x => M x * u x) 2 μ) ∧
          (∀ i : Fin 4, MemLp (fun x => M x * g i x + A i x * u x) 2 μ) ∧
          W Ω (fun x => M x * u x) (fun i x => M x * g i x + A i x * u x) := by
  intro E4 basis d₀ m₀ W₀ n₀ t₀ sg₀ r R q hr hR Ω μ₀ c hc a₀ M₀ A₀
  have hDiff (x : E) (hx : x ∈ ball r) : DifferentiableAt ℝ c x :=
    (hc.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hR.le hx))).differentiableAt (by simp)
  refine ⟨fun x hx hx₀ i => read_coefficient_deriv q (u := a) (β := fun y => sg (t y))
    (a_deriv hx₀) (hDiff x hx) i,?_⟩
  obtain ⟨c₀,hc₀,hGerm⟩ := extend_smooth_coefficient hr hR c hc
  obtain ⟨C,hC,hBound⟩ := coefficient_bounds hr q hc₀
  let Mn := fun l => coefficient q (aε l) c₀
  let An := fun l => coefficientDeriv q (aε l) (fun y => slope l (t y)) c₀
  have hMn (l : ℕ) : ContDiff ℝ ∞ (Mn l) := ((aε_smooth l).pow q).mul hc₀
  have hRead (l : ℕ) (i : Fin 4) (x : E) : d (Mn l) i x = An l i x :=
    read_coefficient_deriv q (aε_deriv l x) (hc₀.differentiable (by simp) x) i
  have hLim (x : E) (hx : x ∈ ball r) :
      Tendsto (fun l => Mn l x) atTop (𝓝 (M₀ x)) ∧
      ∀ i, Tendsto (fun l => An l i x) atTop (𝓝 (A₀ i x)) := by
    have hC0 := (hGerm x hx).eq_of_nhds
    have hD0 := (hGerm x hx).fderiv_eq (𝕜 := ℝ)
    obtain ⟨h₀,h₁⟩ := coefficient_limits q c₀ x
    constructor
    · have he : coefficient q a c₀ x = M₀ x := by
        unfold coefficient
        rw [hC0]
        rfl
      rw [← he]
      exact h₀
    · intro i
      have he : coefficientDeriv q a (fun y => sg (t y)) c₀ i x = A₀ i x := by
        unfold coefficientDeriv d
        rw [hD0,hC0]
        rfl
      rw [← he]
      exact h₁ i
  refine ⟨C,hC,?_⟩
  exact weak_product_of_approximants (zero_le_one.trans hC) Mn An M₀ A₀ hMn hRead hBound hLim

run_cmd recordBoundary "ACTUAL_REFLECTED_POWERS_WEAK_JET"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalReflectedNormalFactorsActOnTheActualWeakJet
