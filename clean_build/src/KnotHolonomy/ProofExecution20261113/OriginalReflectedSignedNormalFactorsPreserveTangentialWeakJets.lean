import KnotHolonomy.ProofExecution20261113.OriginalReflectedNormalFactorsActOnTheActualWeakJet

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalReflectedSignedNormalFactorsPreserveTangentialWeakJets

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B988:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b471b70f941d_B988_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B988" then
    IO.FS.withFile "B988_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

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


private def normal_factor (signed : Bool) (q : ℕ) (s : ℝ) : ℝ :=
  (if signed then sg s else 1) * (1 - |s|)^q

private def smooth_factor (signed : Bool) (q : ℕ) (k : ℕ) (s : ℝ) : ℝ :=
  (if signed then slope k s else 1) * (1 - radius k s)^q

private theorem smooth_factor_smooth (signed : Bool) (q : ℕ) (k : ℕ) :
    ContDiff ℝ ∞ (smooth_factor signed q k) := by
  have hRad : ContDiff ℝ ∞ (radius k) := by
    have h : ContDiff ℝ ∞ (fun s : ℝ => s^2 + (eps k)^2) :=
      (contDiff_id.pow 2).add contDiff_const
    apply contDiff_iff_contDiffAt.mpr
    intro s
    exact h.contDiffAt.sqrt (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (eps_pos _) _)))
  have hSlope : ContDiff ℝ ∞ (slope k) :=
    contDiff_id.div hRad (fun s => (radius_pos k s).ne')
  have hWeight : ContDiff ℝ ∞ (fun s => (1 - radius k s)^q) :=
    (contDiff_const.sub hRad).pow q
  cases signed
  · exact contDiff_const.mul hWeight
  · exact hSlope.mul hWeight

private theorem factor_limit (signed : Bool) (q : ℕ) (s : ℝ) :
    Tendsto (fun k => smooth_factor signed q k s) atTop (𝓝 (normal_factor signed q s)) := by
  have ha : Tendsto (fun k => (1 - radius k s)^q) atTop (𝓝 ((1 - |s|)^q)) :=
    (tendsto_const_nhds.sub (radius_limit s)).pow q
  cases signed
  · exact tendsto_const_nhds.mul ha
  · exact (slope_limit s).mul ha

private theorem factor_differentiable (signed : Bool) (q : ℕ) {s : ℝ} (hs : s ≠ 0) :
    DifferentiableAt ℝ (normal_factor signed q) s := by
  have hOne : DifferentiableAt ℝ (fun _ : ℝ => (1 : ℝ)) s := differentiableAt_const _
  have hId : DifferentiableAt ℝ (fun y : ℝ => y) s := differentiableAt_id
  rcases lt_or_gt_of_ne hs with hNeg | hPos
  · have h : DifferentiableAt ℝ (fun y : ℝ => (if signed then (-1 : ℝ) else 1) * (1 - (-y))^q) s :=
      (differentiableAt_const _).mul ((hOne.sub hId.neg).pow q)
    apply h.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hNeg] with y hy
    have hy' : y < 0 := hy
    simp only [normal_factor, sg, ite_eq_right (not_lt_of_ge hy'.le), ite_eq_left hy', abs_of_neg hy']
  · have h : DifferentiableAt ℝ (fun y : ℝ => (if signed then (1 : ℝ) else 1) * (1 - y)^q) s :=
      (differentiableAt_const _).mul ((hOne.sub hId).pow q)
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hPos] with y hy
    have hy' : 0 < y := hy
    simp only [normal_factor, sg, ite_eq_left hy', abs_of_pos hy']

private theorem tangent_coordinate_zero {i : Fin 4} (hi : i ≠ n) : coordinate (b i) = 0 := by
  have hBasis (j : Fin 4) : (EuclideanSpace.basisFun (Fin 4) ℝ) j = b j := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  rw [t_read, t, ← hBasis i, ← hBasis n]
  exact (EuclideanSpace.basisFun (Fin 4) ℝ).inner_eq_zero hi

private theorem tangential_product_read {B : ℝ → ℝ} {c : E → ℝ} {x : E} {i : Fin 4}
    (hi : i ≠ n) (hB : DifferentiableAt ℝ B (t x)) (hc : DifferentiableAt ℝ c x) :
    d (fun z => B (t z) * c z) i x = B (t x) * d c i x := by
  have hT := (t_deriv x).differentiableAt
  have hComposition := hB.comp x hT
  have hZero : d (B ∘ t) i x = 0 := by
    change fderiv ℝ (B ∘ t) x (b i) = 0
    rw [fderiv_comp x hB hT, (t_deriv x).fderiv,
      ContinuousLinearMap.comp_apply, tangent_coordinate_zero hi, map_zero]
  change fderiv ℝ (fun z => (B ∘ t) z * c z) x (b i) = _
  rw [fderiv_fun_mul hComposition hc]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change B (t x) * d c i x + c x * d (B ∘ t) i x = _
  rw [hZero, mul_zero, add_zero]

private theorem factor_bound {r : ℝ} {x : E} (hx : x ∈ ball r) (signed : Bool) (q k : ℕ) :
    |smooth_factor signed q k (t x)| ≤ (r + 2)^q := by
  have hRad := radius_pos k (t x)
  have hAbs : |1 - radius k (t x)| ≤ r + 2 := by
    have h := abs_sub_le (1 : ℝ) 0 (radius k (t x))
    rw [sub_zero, zero_sub, abs_neg, abs_one, abs_of_nonneg hRad.le] at h
    exact h.trans (by linarith [radius_le k (t x),
      normal_coordinate_bound (Metric.ball_subset_closedBall hx), eps_le_one k])
  have hSign : |if signed then slope k (t x) else (1 : ℝ)| ≤ 1 := by
    cases signed
    · simp
    · exact abs_slope_le k (t x)
  unfold smooth_factor
  rw [abs_mul, abs_pow]
  refine (mul_le_mul hSign (pow_le_pow_left₀ (abs_nonneg _) hAbs q)
    (pow_nonneg (abs_nonneg _) _) zero_le_one).trans ?_
  rw [one_mul]

private theorem coefficient_bounds {r : ℝ} (hr : 0 < r) (signed : Bool) (q : ℕ)
    {c : E → ℝ} (hc : ContDiff ℝ ∞ c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k x, x ∈ ball r →
      |smooth_factor signed q k (t x) * c x| ≤ C ∧
      ∀ i, |smooth_factor signed q k (t x) * d c i x| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn hc.continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn
    (hc.continuous_fderiv (by simp)).continuousOn
  let K := max 1 (max C₀ C₁)
  let P := r + 2
  let C := 1 + P^q*K
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hCF : P^q*K ≤ C := by dsimp only [C]; linarith
  have hC : 1 ≤ C := by dsimp only [C]; exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hP q) hK)
  refine ⟨C, hC, fun k x hx => ?_⟩
  have hxK := Metric.ball_subset_closedBall hx
  have hcBound : |c x| ≤ K :=
    (hC₀ x hxK).trans ((le_max_left C₀ C₁).trans (le_max_right _ _))
  have hdBound (i : Fin 4) : |d c i x| ≤ K := by
    change ‖fderiv ℝ c x (b i)‖ ≤ K
    calc
      _ ≤ ‖fderiv ℝ c x‖ * ‖b i‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by rw [basis_unit, mul_one]; exact (hC₁ x hxK).trans ((le_max_right C₀ C₁).trans (le_max_right _ _))
  have hMul (y : ℝ) (hy : |y| ≤ K) : |smooth_factor signed q k (t x) * y| ≤ C := by
    rw [abs_mul]
    exact (mul_le_mul (factor_bound hx signed q k) hy (abs_nonneg _) (pow_nonneg hP _)).trans hCF
  exact ⟨hMul _ hcBound, fun i => hMul _ (hdBound i)⟩

run_cmd recordBoundary "SAME_SIGNED_AND_UNSIGNED_FACTORS_HAVE_BOUNDED_TANGENTIAL_APPROXIMANTS"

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

private def WeakDirectional (r : ℝ) (u v : E → ℝ) (i : Fin 4) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball r →
    (∫ x, v x * φ x ∂(μ r)) = -(∫ x, u x * d φ i x ∂(μ r))

private theorem weak_product_limit {r C : ℝ} {i : Fin 4} (hC : 0 ≤ C)
    (Mn An : ℕ → E → ℝ) (M A : E → ℝ)
    (hSmooth : ∀ k, ContDiff ℝ ∞ (Mn k))
    (hDeriv : ∀ k x, d (Mn k) i x = An k x)
    (hBoundM : ∀ k x, x ∈ ball r → |Mn k x| ≤ C)
    (hBoundA : ∀ k x, x ∈ ball r → |An k x| ≤ C)
    (hLimM : ∀ x ∈ ball r, Tendsto (fun k => Mn k x) atTop (𝓝 (M x)))
    (hLimA : ∀ x ∈ ball r, Tendsto (fun k => An k x) atTop (𝓝 (A x)))
    (hBoundM₀ : ∀ x ∈ ball r, |M x| ≤ C) (hBoundA₀ : ∀ x ∈ ball r, |A x| ≤ C)
    {u v : E → ℝ} (hu : MemLp u 2 (μ r)) (hv : MemLp v 2 (μ r))
    (hw : WeakDirectional r u v i) :
    MemLp (fun x => M x * u x) 2 (μ r) ∧
    MemLp (fun x => M x * v x + A x * u x) 2 (μ r) ∧
    WeakDirectional r (fun x => M x * u x) (fun x => M x * v x + A x * u x) i := by
  let _ : IsFiniteMeasure (μ r) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hAE : ∀ᵐ x ∂(μ r), x ∈ ball r := ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hM (k : ℕ) : AEStronglyMeasurable (Mn k) (μ r) := (hSmooth k).continuous.aestronglyMeasurable
  have hA (k : ℕ) : AEStronglyMeasurable (An k) (μ r) := by
    rw [← funext (hDeriv k)]
    exact (((hSmooth k).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have hM₀ : AEStronglyMeasurable M (μ r) := aestronglyMeasurable_of_tendsto_ae atTop hM (hAE.mono hLimM)
  have hA₀ : AEStronglyMeasurable A (μ r) := aestronglyMeasurable_of_tendsto_ae atTop hA (hAE.mono hLimA)
  refine ⟨bounded_product_memLp hu hM₀ hBoundM₀,
    (bounded_product_memLp hv hM₀ hBoundM₀).add (bounded_product_memLp hu hA₀ hBoundA₀), ?_⟩
  intro φ hφ hK hS
  have huI := hu.integrable (by norm_num)
  have hvI := hv.integrable (by norm_num)
  have hdC : Continuous (d φ i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨_, hI₁, hT₁⟩ := weighted_test_limit hC hvI hφ.continuous Mn M hM hBoundM hLimM
  obtain ⟨hAll₂, _, hT₂⟩ := weighted_test_limit hC huI hdC Mn M hM hBoundM hLimM
  obtain ⟨hAll₃, hI₃, hT₃⟩ := weighted_test_limit hC huI hφ.continuous An A hA hBoundA hLimA
  let I₁ := fun k => ∫ x, v x * Mn k x * φ x ∂(μ r)
  let I₂ := fun k => ∫ x, u x * Mn k x * d φ i x ∂(μ r)
  let I₃ := fun k => ∫ x, u x * An k x * φ x ∂(μ r)
  have hEq (k : ℕ) : I₁ k = -(I₂ k + I₃ k) := by
    let ψ := fun x => Mn k x * φ x
    have hψ : ContDiff ℝ ∞ ψ := (hSmooth k).mul hφ
    have hψK : HasCompactSupport ψ := hK.mul_left
    have hψS : tsupport ψ ⊆ ball r := tsupport_mul_subset_right.trans hS
    have hRead (x : E) : d ψ i x = Mn k x * d φ i x + An k x * φ x := by
      change fderiv ℝ (fun y => Mn k y * φ y) x (b i) = _
      rw [fderiv_fun_mul ((hSmooth k).differentiable (by simp) x) (hφ.differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      change Mn k x * d φ i x + φ x * d (Mn k) i x = _
      rw [hDeriv k, mul_comm (φ x)]
    have h := hw ψ hψ hψK hψS
    have hL : (fun x => v x * ψ x) = fun x => v x * Mn k x * φ x :=
      funext fun x => (mul_assoc _ _ _).symm
    have hR : (fun x => u x * d ψ i x) =
        fun x => u x * Mn k x * d φ i x + u x * An k x * φ x := by
      funext x
      rw [hRead]
      ring
    rw [hL, hR, integral_add (hAll₂ k) (hAll₃ k)] at h
    exact h
  have hTf : Tendsto (fun k => -(I₂ k + I₃ k)) atTop
      (𝓝 (-((∫ x, u x * M x * d φ i x ∂(μ r)) + (∫ x, u x * A x * φ x ∂(μ r))))) :=
    (hT₂.add hT₃).neg
  rw [← funext hEq] at hTf
  have hLimit := tendsto_nhds_unique hT₁ hTf
  have hL : (fun x => (M x * v x + A x * u x) * φ x) =
      fun x => v x * M x * φ x + u x * A x * φ x := by
    funext x
    ring
  have hR : (fun x => (M x * u x) * d φ i x) = fun x => u x * M x * d φ i x := by
    funext x
    ring
  change (∫ x, (M x * v x + A x * u x) * φ x ∂(μ r)) =
    -(∫ x, (M x * u x) * d φ i x ∂(μ r))
  rw [hL, hR, integral_add hI₁ hI₃]
  linarith

run_cmd recordBoundary "SAME_SCALAR_WEAK_TESTS_PASS_TO_THE_DOMINATED_LIMIT"

set_option linter.unusedTactic false in
theorem the_original_reflected_signed_normal_factors_preserve_the_same_tangential_weak_jet :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun x : E4 => inner ℝ x (b n);
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (b i);
  let sg := fun s : ℝ => if 0 < s then (1 : ℝ) else if s < 0 then -1 else 0;
  ∀ (r R : ℝ) (q : ℕ), 0 < r → r < R →
    let Q := Metric.ball (0 : E4) r;
    let μ := (volume : Measure E4).restrict Q;
    let WD := fun (u v : E4 → ℝ) (ℓ : Fin 4) =>
      ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
        (∫ x : E4, v x * φ x ∂μ) = -(∫ x : E4, u x * d φ ℓ x ∂μ);
    ∀ (signed : Bool) (c : E4 → ℝ), ContDiffOn ℝ ∞ c (Metric.ball (0 : E4) R) →
      let a := fun x : E4 => 1 - |t x|;
      let β := fun x : E4 => if signed then sg (t x) else 1;
      let M := fun x : E4 => β x * a x ^ q * c x;
      let Mℓ := fun (ℓ : Fin 4) (x : E4) => β x * a x ^ q * d c ℓ x;
      ∃ C : ℝ, 1 ≤ C ∧
        (∀ x ∈ Q, |M x| ≤ C) ∧
        ∀ ℓ : Fin 4, ℓ ≠ n →
          (∀ x ∈ Q, |Mℓ ℓ x| ≤ C ∧ (t x ≠ 0 → d M ℓ x = Mℓ ℓ x)) ∧
          ∀ u v : E4 → ℝ, MemLp u 2 μ → MemLp v 2 μ → WD u v ℓ →
            let product := fun x : E4 => M x * u x;
            let derivative := fun x : E4 => M x * v x + Mℓ ℓ x * u x;
            MemLp product 2 μ ∧ MemLp derivative 2 μ ∧ WD product derivative ℓ := by
  intro E4 b n t d sg r R q hr hR Q μ WD signed c hc a β M Mℓ
  obtain ⟨c₀, hc₀, hGerm⟩ := extend_smooth_coefficient hr hR c hc
  obtain ⟨C, hC, hBounds⟩ := coefficient_bounds hr signed q hc₀
  let Mn (k : ℕ) (x : E4) : ℝ := smooth_factor signed q k (t x) * c₀ x
  let An (k : ℕ) (i : Fin 4) (x : E4) : ℝ := smooth_factor signed q k (t x) * d c₀ i x
  have hSmooth (k : ℕ) : ContDiff ℝ ∞ (Mn k) :=
    ((smooth_factor_smooth signed q k).comp t_smooth).mul hc₀
  have hRead (k : ℕ) (i : Fin 4) (hi : i ≠ n) (x : E4) : d (Mn k) i x = An k i x :=
    tangential_product_read hi ((smooth_factor_smooth signed q k).differentiable (by simp) _)
      (hc₀.differentiable (by simp) x)
  have hMlim (x : E4) (hx : x ∈ Q) : Tendsto (fun k => Mn k x) atTop (𝓝 (M x)) := by
    have h := (factor_limit signed q (t x)).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => c₀ x) atTop (𝓝 (c₀ x)))
    have hAt : normal_factor signed q (t x) * c₀ x = M x := by
      rw [(hGerm x hx).eq_of_nhds]
      rfl
    rw [← hAt]
    exact h
  have hAlim (i : Fin 4) (x : E4) (hx : x ∈ Q) :
      Tendsto (fun k => An k i x) atTop (𝓝 (Mℓ i x)) := by
    have h := (factor_limit signed q (t x)).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => d c₀ i x) atTop (𝓝 (d c₀ i x)))
    have hd : d c₀ i x = d c i x :=
      DFunLike.congr_fun ((hGerm x hx).fderiv_eq (𝕜 := ℝ)) (b i)
    have hAt : normal_factor signed q (t x) * d c₀ i x = Mℓ i x := by
      rw [hd]
      rfl
    rw [← hAt]
    exact h
  have hMbound (x : E4) (hx : x ∈ Q) : |M x| ≤ C :=
    le_of_tendsto (hMlim x hx).abs (Eventually.of_forall fun k => (hBounds k x hx).1)
  have hAbound (i : Fin 4) (x : E4) (hx : x ∈ Q) : |Mℓ i x| ≤ C :=
    le_of_tendsto (hAlim i x hx).abs (Eventually.of_forall fun k => (hBounds k x hx).2 i)
  refine ⟨C, hC, hMbound, ?_⟩
  intro ℓ hℓ
  refine ⟨fun x hx => ⟨hAbound ℓ x hx, ?_⟩, ?_⟩
  · intro hPlane
    have hcDiff := (hc.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hR.le hx))).differentiableAt (by simp)
    exact tangential_product_read hℓ (factor_differentiable signed q hPlane) hcDiff
  · intro u v hu hv hW product derivative
    exact weak_product_limit (zero_le_one.trans hC) Mn (fun k => An k ℓ) M (Mℓ ℓ)
      hSmooth (fun k => hRead k ℓ hℓ)
      (fun k x hx => (hBounds k x hx).1) (fun k x hx => (hBounds k x hx).2 ℓ)
      hMlim (hAlim ℓ) hMbound (hAbound ℓ) hu hv hW

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalReflectedSignedNormalFactorsPreserveTangentialWeakJets
