import KnotHolonomy.ProofExecution20261113.FourCoordinateCompactSmoothHessianLp

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalBallInteriorHasItsActualLocalHessianLpEstimate

open scoped BigOperators InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1037:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B355"

private abbrev X := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev B : Set X := Metric.ball (0 : X) 1
private abbrev C : Set X := Metric.closedBall (0 : X) 1
private abbrev μ : Measure X := (volume : Measure X).restrict B
private abbrev μr (r : ℝ) : Measure X := (volume : Measure X).restrict (Metric.ball (0 : X) r)
private abbrev d (v : X → ℝ) (i : Fin 4) (x : X) := fderiv ℝ v x (b i)
private abbrev dc (v : X → ℝ) (i : Fin 4) (x : X) := fderivWithin ℝ v C x (b i)
private abbrev dd (v : X → ℝ) (i j : Fin 4) := d (d v i) j
private abbrev ddc (v : X → ℝ) (i j : Fin 4) := dc (dc v i) j
private def lap (v : X → ℝ) (x : X) : ℝ := ∑ i : Fin 4, dd v i i x
private def lapC (v : X → ℝ) (x : X) : ℝ := ∑ i : Fin 4, ddc v i i x

private theorem unique_closed_ball : UniqueDiffOn ℝ C := by
  apply uniqueDiffOn_convex (convex_closedBall (0 : X) 1)
  refine ⟨0, ?_⟩
  change (0 : X) ∈ interior (Metric.closedBall (0 : X) 1)
  rw [interior_closedBall (0 : X) (by norm_num : (1 : ℝ) ≠ 0)]
  exact Metric.mem_ball_self (by norm_num)

private theorem d_smooth {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) : ContDiff ℝ ∞ (d f i) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem dc_smooth {f : X → ℝ} (hf : ContDiffOn ℝ ∞ f C) (i : Fin 4) :
    ContDiffOn ℝ ∞ (dc f i) C :=
  (hf.fderivWithin unique_closed_ball (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem lap_smooth {f : X → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lap f) := by
  unfold lap
  exact ContDiff.sum fun i _ => d_smooth (d_smooth hf i) i

private theorem lapC_smooth {f : X → ℝ} (hf : ContDiffOn ℝ ∞ f C) :
    ContDiffOn ℝ ∞ (lapC f) C := by
  unfold lapC
  exact ContDiffOn.sum fun i _ => dc_smooth (dc_smooth hf i) i

private theorem dc_interior (f : X → ℝ) (i : Fin 4) : EqOn (dc f i) (d f i) B := by
  intro x hx
  have hC : C ∈ 𝓝 x :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds hx) Metric.ball_subset_closedBall
  exact congrArg (fun L : X →L[ℝ] ℝ => L (b i)) (fderivWithin_of_mem_nhds hC)

private theorem same_interior_jet {f g : X → ℝ} {W : Set X} (hW : IsOpen W)
    (hWB : W ⊆ B) (he : EqOn f g W) :
    (∀ i : Fin 4, EqOn (d f i) (dc g i) W) ∧
      (∀ i j : Fin 4, EqOn (dd f i j) (ddc g i j) W) := by
  have hD (i : Fin 4) : EqOn (d f i) (dc g i) W := by
    intro x hx
    have hGerm : f =ᶠ[𝓝 x] g :=
      (show ∀ᶠ y in 𝓝 x, y ∈ W from hW.mem_nhds hx).mono fun y hy => he hy
    exact (congrArg (fun L : X →L[ℝ] ℝ => L (b i)) hGerm.fderiv_eq).trans
      (dc_interior g i (hWB hx)).symm
  refine ⟨hD, ?_⟩
  intro i j x hx
  have hGerm : d f i =ᶠ[𝓝 x] dc g i :=
    (show ∀ᶠ y in 𝓝 x, y ∈ W from hW.mem_nhds hx).mono fun y hy => hD i hy
  exact (congrArg (fun L : X →L[ℝ] ℝ => L (b j)) hGerm.fderiv_eq).trans
    (dc_interior (dc g i) j (hWB hx)).symm

private theorem lap_interior (f : X → ℝ) : EqOn (lap f) (lapC f) B := by
  intro x hx
  unfold lap lapC
  exact Finset.sum_congr rfl fun i _ =>
    (same_interior_jet Metric.isOpen_ball (Subset.rfl : B ⊆ B) (fun _ _ => rfl)).2 i i hx

private theorem cutoff_supported {χ u : X → ℝ} :
    tsupport (fun x => χ x * u x) ⊆ tsupport χ := by
  apply closure_minimal _ (isClosed_tsupport χ)
  intro x hx
  by_contra hn
  change χ x * u x ≠ 0 at hx
  exact hx (by rw [image_eq_zero_of_notMem_tsupport hn, zero_mul])

private theorem cutoff_smooth {a u : X → ℝ} (ha : ContDiff ℝ ∞ a) (hu : ContDiffOn ℝ ∞ u C)
    (hSupport : tsupport a ⊆ B) : ContDiff ℝ ∞ (fun x => a x * u x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ B
  · exact ha.contDiffAt.mul
      ((hu.mono Metric.ball_subset_closedBall).contDiffAt (Metric.isOpen_ball.mem_nhds hx))
  · have hs : x ∉ tsupport a := fun h => hx (hSupport h)
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ (tsupport a)ᶜ :=
      (isClosed_tsupport a).isOpen_compl.mem_nhds hs
    have hzero : ContDiffAt ℝ ∞ (fun _ : X => (0 : ℝ)) x := contDiffAt_const
    exact hzero.congr_of_eventuallyEq (hNear.mono fun y hy => by
      change a y * u y = (0 : ℝ)
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul])

private theorem d_add {f g : X → ℝ} {x : X} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 4) :
    d (fun y => f y + g y) i x = d f i x + d g i x := by
  exact congrArg (fun L : X →L[ℝ] ℝ => L (b i)) (fderiv_fun_add hf hg)

private theorem d_mul {f g : X → ℝ} {x : X} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 4) :
    d (fun y => f y * g y) i x = f x * d g i x + g x * d f i x := by
  change fderiv ℝ (fun y => f y * g y) x (b i) = _
  rw [fderiv_fun_mul hf hg]
  rfl

private theorem lap_mul {f g : X → ℝ} {x : X} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    lap (fun y => f y * g y) x =
      f x * lap g x + lap f x * g x + ∑ i : Fin 4, (2 * d f i x) * d g i x := by
  have hf' := hf.differentiableAt (by norm_num)
  have hg' := hg.differentiableAt (by norm_num)
  have hDf (i : Fin 4) : DifferentiableAt ℝ (d f i) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hDg (i : Fin 4) : DifferentiableAt ℝ (d g i) x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hdiag (i : Fin 4) :
      dd (fun y => f y * g y) i i x = f x * dd g i i x + dd f i i x * g x +
        (2 * d f i x) * d g i x := by
    have hGerm : d (fun y => f y * g y) i =ᶠ[𝓝 x]
        (fun y => f y * d g i y + g y * d f i y) := by
      filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hyf hyg
      exact d_mul (hyf.differentiableAt (by norm_num)) (hyg.differentiableAt (by norm_num)) i
    change fderiv ℝ (d (fun y => f y * g y) i) x (b i) = _
    rw [hGerm.fderiv_eq]
    change d (fun y => f y * d g i y + g y * d f i y) i x = _
    rw [d_add (f := fun y => f y * d g i y) (g := fun y => g y * d f i y)
      (hf'.mul (hDg i)) (hg'.mul (hDf i)) i,
      d_mul hf' (hDg i) i, d_mul hg' (hDf i) i]
    ring
  simp only [lap, hdiag, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]

private theorem lap_supported {v : X → ℝ} :
    Function.support (lap v) ⊆ tsupport v := by
  intro x hx
  by_contra hn
  change lap v x ≠ 0 at hx
  apply hx
  unfold lap
  apply Finset.sum_eq_zero
  intro i _
  have hs : tsupport (dd v i i) ⊆ tsupport v :=
    (tsupport_fderiv_apply_subset ℝ (b i)).trans (tsupport_fderiv_apply_subset ℝ (b i))
  exact image_eq_zero_of_notMem_tsupport (fun h => hn (hs h))

private abbrev ep (p : ℝ) := ENNReal.ofReal p
private abbrev normP (p : ℝ) (ν : Measure X) (f : X → ℝ) := (eLpNorm f (ep p) ν).toReal

private theorem norm_add {p : ℝ} {ν : Measure X} (hp : 1 ≤ ep p) {f g : X → ℝ}
    (hf : MemLp f (ep p) ν) (hg : MemLp g (ep p) ν) :
    normP p ν (f + g) ≤ normP p ν f + normP p ν g := by
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (μ := ν) (f := f) (g := g) hp)
  rwa [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] at h

private theorem norm_sum {p : ℝ} {ν : Measure X} (hp : 1 ≤ ep p) {ι : Type*}
    (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) (ep p) ν) :
    normP p ν (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, normP p ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hzero : eLpNorm (0 : X → ℝ) (ep p) ν = 0 := eLpNorm_zero
    change (eLpNorm (0 : X → ℝ) (ep p) ν).toReal ≤ 0
    rw [hzero, ENNReal.toReal_zero]
  | @insert i s hi ih =>
    have hmem : ∀ j ∈ s, MemLp (f j) (ep p) ν :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact (norm_add hp (hf i (Finset.mem_insert_self _ _)) (memLp_finsetSum _ hmem)).trans
      (add_le_add le_rfl (ih hmem))

private theorem norm_root {p : ℝ} {ν : Measure X} (hp : 0 < p) {f : X → ℝ}
    (hf : MemLp f (ep p) ν) :
    eLpNorm f (ep p) ν = (∫⁻ x : X, ENNReal.ofReal (|f x| ^ p) ∂ν) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  congr 1
  apply lintegral_congr
  intro x
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

private theorem norm_from_powers {p : ℝ} {ν : Measure X} (hp : 0 < p) {f g : X → ℝ}
    (hf : MemLp f (ep p) ν) (hg : MemLp g (ep p) ν) {A : ℝ≥0∞} (hA : A ≠ (∞ : ℝ≥0∞))
    (h : (∫⁻ x : X, ENNReal.ofReal (|f x| ^ p) ∂ν) ≤
      A * ∫⁻ x : X, ENNReal.ofReal (|g x| ^ p) ∂ν) :
    normP p ν f ≤ A.toReal ^ (1 / p) * normP p ν g := by
  have hx := ENNReal.rpow_le_rpow h (one_div_nonneg.mpr hp.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),
    ← norm_root hp hf, ← norm_root hp hg] at hx
  have hTop := ENNReal.mul_ne_top
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) hA).ne hg.eLpNorm_ne_top
  have he := ENNReal.toReal_mono hTop hx
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at he

private def rawConstant (p : ℝ) : ℝ :=
  let C := ((36 / (2 * Real.pi ^ 2)) * (32 : ℝ)) * (2 * (volume : Measure X).real B)
  let q := p / (p - 1)
  let K := q * (2 * (689 + 4 * C) / (q - 1) + 4 / (2 - q))
  K ^ (p / q)

private def kappa (p : ℝ) : ℝ := 1 + 16 * (ENNReal.ofReal (rawConstant p)).toReal ^ (1 / p)

private theorem kappa_pos (p : ℝ) : 0 < kappa p := by unfold kappa; positivity

private theorem flat_bound {p : ℝ} (hp : 2 < p) {v : X → ℝ} (hv : ContDiff ℝ ∞ v)
    (hK : HasCompactSupport v) :
    MemLp (lap v) (ep p) volume ∧ (∀ i j, MemLp (dd v i j) (ep p) volume) ∧
    (∑ i : Fin 4, ∑ j : Fin 4, normP p volume (dd v i j)) ≤ kappa p * normP p volume (lap v) := by
  have hB :=
    FourCoordinateCompactSmoothHessianLp.original_compact_smooth_hessian_strong_above_two v hv hK p hp
  have hΔ : MemLp (lap v) (ep p) volume := (hB 0 0).1
  have hdd (i j : Fin 4) : MemLp (dd v i j) (ep p) volume := (hB i j).2.1
  refine ⟨hΔ, hdd, ?_⟩
  let Cp := (ENNReal.ofReal (rawConstant p)).toReal ^ (1 / p) * normP p volume (lap v)
  have hb (i j : Fin 4) : normP p volume (dd v i j) ≤ Cp :=
    norm_from_powers (A := ENNReal.ofReal (rawConstant p)) (by linarith)
      (hdd i j) hΔ ENNReal.ofReal_ne_top (hB i j).2.2
  calc
    _ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, Cp :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j
    _ = 16 * Cp := by simp; ring
    _ ≤ kappa p * normP p volume (lap v) := by
      have hn : 0 ≤ normP p volume (lap v) := ENNReal.toReal_nonneg
      unfold kappa
      dsimp only [Cp]
      nlinarith only [hn]

private theorem ball_memLp {p : ℝ} {f : X → ℝ} (hf : ContinuousOn f C) :
    MemLp f (ep p) μ := by
  let _ : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : X) 1).exists_bound_of_continuousOn hf
  apply (memLp_const K).mono' ((hf.mono Metric.ball_subset_closedBall).aestronglyMeasurable
    Metric.isOpen_ball.measurableSet)
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact hK x (Metric.ball_subset_closedBall hx)

private theorem norm_mul_coeff {p : ℝ} {a f : X → ℝ} {K : ℝ}
    (ha : Continuous a) (hf : MemLp f (ep p) μ) (hK : 0 ≤ K)
    (hBound : ∀ x ∈ C, ‖a x‖ ≤ K) :
    MemLp (fun x => a x * f x) (ep p) μ ∧
      normP p μ (fun x => a x * f x) ≤ K * normP p μ f := by
  have hPoint : ∀ᵐ x ∂μ, ‖a x * f x‖ ≤ K * ‖f x‖ := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hBound x (Metric.ball_subset_closedBall hx)) (norm_nonneg _)
  have hMeas : AEStronglyMeasurable (fun x => a x * f x) μ :=
    ha.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hMem : MemLp (fun x => a x * f x) (ep p) μ := by
    apply (hf.const_smul K).of_le hMeas
    filter_upwards [hPoint] with x hx
    change ‖a x * f x‖ ≤ ‖K • f x‖
    rw [norm_smul, Real.norm_eq_abs K, abs_of_nonneg hK]
    exact hx
  refine ⟨hMem, ?_⟩
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hMeas hPoint (ep p)
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] using ht

run_cmd recordBoundary "SAME_PHYSICAL_CUTOFF_PRODUCT_AND_JETS"

private abbrev cross (a : X → ℝ) (i : Fin 4) (x : X) := 2 * d a i x

private theorem cutoff_bounds {a : X → ℝ} (ha : ContDiff ℝ ∞ a) :
    ∃ K > (0 : ℝ), (∀ x ∈ C, ‖a x‖ ≤ K) ∧
      (∀ x ∈ C, ‖lap a x‖ ≤ K) ∧ ∀ i : Fin 4, ∀ x ∈ C, ‖cross a i x‖ ≤ K := by
  have hC := isCompact_closedBall (0 : X) 1
  obtain ⟨c₀, hc₀⟩ := hC.exists_bound_of_continuousOn ha.continuous.continuousOn
  obtain ⟨c₂, hc₂⟩ := hC.exists_bound_of_continuousOn (lap_smooth ha).continuous.continuousOn
  have h₁ (i : Fin 4) : ∃ c : ℝ, ∀ x ∈ C, ‖cross a i x‖ ≤ c :=
    hC.exists_bound_of_continuousOn (continuous_const.mul (d_smooth ha i).continuous).continuousOn
  choose c₁ hc₁ using h₁
  let K : ℝ := 1 + |c₀| + |c₂| + ∑ i : Fin 4, |c₁ i|
  have hSum : 0 ≤ ∑ i : Fin 4, |c₁ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc₀' : c₀ ≤ K := by dsimp only [K]; linarith [le_abs_self c₀, abs_nonneg c₂]
  have hc₂' : c₂ ≤ K := by dsimp only [K]; linarith [le_abs_self c₂, abs_nonneg c₀]
  have hc₁' (i : Fin 4) : c₁ i ≤ K := by
    have h := (le_abs_self (c₁ i)).trans (Finset.single_le_sum
      (f := fun j : Fin 4 => |c₁ j|) (fun j _ => abs_nonneg (c₁ j)) (Finset.mem_univ i))
    dsimp only [K]
    linarith [abs_nonneg c₀, abs_nonneg c₂]
  exact ⟨K, by dsimp only [K]; positivity,
    fun x hx => (hc₀ x hx).trans hc₀', fun x hx => (hc₂ x hx).trans hc₂',
    fun i x hx => (hc₁ i x hx).trans (hc₁' i)⟩

private theorem cutoff_lap_bound {p K : ℝ} (hp : 2 < p) {a u : X → ℝ}
    (ha : ContDiff ℝ ∞ a) (hu : ContDiffOn ℝ ∞ u C)
    (hK : 0 ≤ K) (hA : ∀ x ∈ C, ‖a x‖ ≤ K)
    (hL : ∀ x ∈ C, ‖lap a x‖ ≤ K) (hD : ∀ i : Fin 4, ∀ x ∈ C, ‖cross a i x‖ ≤ K)
    (hS : tsupport (fun x => a x * u x) ⊆ B)
    (hV : ContDiff ℝ ∞ (fun x => a x * u x)) :
    normP p volume (lap (fun x => a x * u x)) ≤
      K * (normP p μ (lapC u) + normP p μ u + ∑ i : Fin 4, normP p μ (dc u i)) := by
  let v : X → ℝ := fun x => a x * u x
  let a₀ : X → ℝ := fun x => a x * lapC u x
  let a₂ : X → ℝ := fun x => lap a x * u x
  let a₁ (i : Fin 4) (x : X) := cross a i x * dc u i x
  let s₁ (x : X) := ∑ i : Fin 4, a₁ i x
  have hv : ContDiff ℝ ∞ v := hV
  have hp₁ : 1 ≤ ep p := by
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p from by linarith))
  obtain ⟨h₀, hn₀⟩ := norm_mul_coeff ha.continuous
    (ball_memLp (p := p) (lapC_smooth hu).continuousOn) hK hA
  obtain ⟨h₂, hn₂⟩ := norm_mul_coeff (lap_smooth ha).continuous
    (ball_memLp (p := p) hu.continuousOn) hK hL
  have hF₁ (i : Fin 4) : MemLp (a₁ i) (ep p) μ ∧
      normP p μ (a₁ i) ≤ K * normP p μ (dc u i) :=
    norm_mul_coeff (continuous_const.mul (d_smooth ha i).continuous)
      (ball_memLp (dc_smooth hu i).continuousOn) hK (hD i)
  have hS₁ : MemLp s₁ (ep p) μ := memLp_finsetSum _ fun i _ => (hF₁ i).1
  have hn₁ : normP p μ s₁ ≤ ∑ i : Fin 4, K * normP p μ (dc u i) :=
    (norm_sum hp₁ _ fun i _ => (hF₁ i).1).trans (Finset.sum_le_sum fun i _ => (hF₁ i).2)
  have he : lap v =ᵐ[μ] a₀ + a₂ + s₁ := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have ha₂ : ContDiffAt ℝ 2 a x := (ha.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt
    have hu₂ : ContDiffAt ℝ 2 u x :=
      ((hu.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mono Metric.ball_subset_closedBall).contDiffAt
        (Metric.isOpen_ball.mem_nhds hx)
    have hl : lap u x = lapC u x := lap_interior u hx
    change lap (fun y => a y * u y) x =
      a x * lapC u x + lap a x * u x + ∑ i : Fin 4, (2 * d a i x) * dc u i x
    rw [lap_mul ha₂ hu₂, hl]
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg ((2 * d a i x) * ·) (dc_interior u i hx).symm
  have hRestrict : normP p volume (lap v) = normP p μ (lap v) :=
    congrArg ENNReal.toReal
      (eLpNorm_restrict_eq_of_support_subset (lap_smooth hv).continuous.aestronglyMeasurable
        (lap_supported.trans hS)).symm
  have hNormE : normP p μ (lap v) = normP p μ (a₀ + a₂ + s₁) :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae he)
  change normP p volume (lap v) ≤ _
  rw [hRestrict, hNormE]
  calc
    _ ≤ normP p μ (a₀ + a₂) + normP p μ s₁ := norm_add hp₁ (h₀.add h₂) hS₁
    _ ≤ (K * normP p μ (lapC u) + K * normP p μ u) +
        ∑ i : Fin 4, K * normP p μ (dc u i) :=
      add_le_add ((norm_add hp₁ h₀ h₂).trans (add_le_add hn₀ hn₂)) hn₁
    _ = K * (normP p μ (lapC u) + normP p μ u + ∑ i : Fin 4, normP p μ (dc u i)) := by
      rw [mul_add K (normP p μ (lapC u) + normP p μ u) (∑ i : Fin 4, normP p μ (dc u i)),
        mul_add K (normP p μ (lapC u)) (normP p μ u), Finset.mul_sum]

private theorem restrict_hessian {p r : ℝ} {u v : X → ℝ}
    (he : ∀ i j : Fin 4, EqOn (dd v i j) (ddc u i j) (Metric.ball (0 : X) r))
    (hv : ∀ i j : Fin 4, MemLp (dd v i j) (ep p) volume) :
    (∀ i j : Fin 4, MemLp (ddc u i j) (ep p) (μr r)) ∧
    (∑ i : Fin 4, ∑ j : Fin 4, normP p (μr r) (ddc u i j)) ≤
      ∑ i : Fin 4, ∑ j : Fin 4, normP p volume (dd v i j) := by
  have hAE (i j : Fin 4) : dd v i j =ᵐ[μr r] ddc u i j :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun _ hx => he i j hx
  have hm : μr r ≤ (volume : Measure X) := Measure.restrict_le_self
  refine ⟨fun i j => ((hv i j).mono_measure hm).ae_eq (hAE i j), ?_⟩
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  calc
    _ = normP p (μr r) (dd v i j) :=
      congrArg ENNReal.toReal (eLpNorm_congr_ae (hAE i j).symm)
    _ ≤ _ := ENNReal.toReal_mono (hv i j).eLpNorm_ne_top (eLpNorm_mono_measure _ hm)

theorem same_original_neumann_value_has_its_lp_hessian_on_each_true_interior_ball :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let B := Metric.ball (0 : E4) 1;
  let C := Metric.closedBall (0 : E4) 1;
  let μ := (volume : Measure E4).restrict B;
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ u C x (b i);
  let lap := fun (u : E4 → ℝ) (x : E4) => ∑ i : Fin 4, d (d u i) i x;
  ∀ (p r : ℝ), 2 < p → 0 < r → r < 1 →
    let ep := ENNReal.ofReal p;
    let N := fun f : E4 → ℝ => (eLpNorm f ep μ).toReal;
    let μr := (volume : Measure E4).restrict (Metric.ball (0 : E4) r);
    let Nr := fun f : E4 → ℝ => (eLpNorm f ep μr).toReal;
    ∃ (χ : ContDiffBump (0 : E4)) (A : ℝ),
      χ.rIn = (r+1)/2 ∧ χ.rOut = (r+3)/4 ∧ 0 < A ∧
      ∀ u : E4 → ℝ, ContDiffOn ℝ ∞ u C →
        let v := fun x => χ x * u x;
        ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ B ∧
        EqOn v u (Metric.closedBall (0 : E4) r) ∧
        (∀ i j : Fin 4, MemLp (d (d u i) j) ep μr) ∧
        (∑ i : Fin 4, ∑ j : Fin 4, Nr (d (d u i) j)) ≤
          A * (N (lap u) + N u + ∑ i : Fin 4, N (d u i)) := by
  dsimp only
  intro p r hp hr hr₁
  let χ : ContDiffBump (0 : X) :=
    ⟨(r + 1) / 2, (r + 3) / 4, by linarith, by linarith⟩
  have hχ : ContDiff ℝ ∞ (χ : X → ℝ) := χ.contDiff
  have hrχ : r < χ.rIn := by change r < (r + 1) / 2; linarith
  have hχ₁ : χ.rOut < 1 := by change (r + 3) / 4 < 1; linarith
  have hχIn₁ : χ.rIn < 1 := χ.rIn_lt_rOut.trans hχ₁
  have hχSupp : tsupport (χ : X → ℝ) ⊆ B := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball hχ₁
  obtain ⟨K, hK, hA, hL, hD⟩ := cutoff_bounds hχ
  refine ⟨χ, kappa p * K, rfl, rfl, mul_pos (kappa_pos p) hK, ?_⟩
  intro u hu
  let v : X → ℝ := fun x => χ x * u x
  have hSupp : tsupport v ⊆ tsupport (χ : X → ℝ) := cutoff_supported
  have hvB : tsupport v ⊆ B := hSupp.trans hχSupp
  have hvK : HasCompactSupport v :=
    (show IsCompact (tsupport (χ : X → ℝ)) from χ.hasCompactSupport).of_isClosed_subset
      (isClosed_tsupport v) hSupp
  have hv : ContDiff ℝ ∞ v := cutoff_smooth hχ hu hχSupp
  have hEq : EqOn v u (Metric.ball (0 : X) χ.rIn) := by
    intro x hx
    change χ x * u x = u x
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_mul]
  have hSmall : Metric.closedBall (0 : X) r ⊆ Metric.ball 0 χ.rIn :=
    Metric.closedBall_subset_ball hrχ
  have hInside : Metric.ball (0 : X) χ.rIn ⊆ B := Metric.ball_subset_ball hχIn₁.le
  have hJet := (same_interior_jet Metric.isOpen_ball hInside hEq).2
  obtain ⟨_, hGlobal, hFlat⟩ := flat_bound hp hv hvK
  obtain ⟨hLocal, hRestrict⟩ := restrict_hessian (p := p) (r := r)
    (fun i j => (hJet i j).mono (Metric.ball_subset_ball hrχ.le)) hGlobal
  have hLap := cutoff_lap_bound hp hχ hu hK.le hA hL hD hvB hv
  refine ⟨hv, hvK, hvB, hEq.mono hSmall, hLocal, ?_⟩
  exact hRestrict.trans (hFlat.trans ((mul_le_mul_of_nonneg_left hLap (kappa_pos p).le).trans_eq
    (mul_assoc (kappa p) K (normP p μ (lapC u) + normP p μ u +
      ∑ i : Fin 4, normP p μ (dc u i))).symm))

run_cmd recordBoundary "SAME_ACTUAL_SMALL_BALL_HESSIAN_ESTIMATE"

end KnotHolonomy.ProofExecution20261113.OriginalBallInteriorHasItsActualLocalHessianLpEstimate
