import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSmoothNeumannInverseHasActualBesovAPrioriEstimate
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallCompatibleNeumannDataHasActualSmoothApproximants

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseHasActualGeneralW2pEstimate

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1084:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_040852108c28_B1084_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1084" then
    IO.FS.withFile "B1084_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


open Metric Function

private abbrev X := S4StereographicMetric.E4
private abbrev B := ball (0:X) 1
private abbrev C := closedBall (0:X) 1
private abbrev S := ↥(sphere (0:X) 1)
private abbrev μ : Measure X := (volume : Measure X).restrict B
private abbrev σ : Measure S := (volume : Measure X).toSphere
private abbrev F := Lp ℝ 2 μ
private abbrev M := Lp ℝ 2 σ
private abbrev G := WithLp 2 (F × M)
private abbrev A := PiLp 2 (fun _ : Fin 5 => F)
private abbrev ep (p : ℝ) := ENNReal.ofReal p
private abbrev Jp (p : ℝ) := Lp ℝ (ep p) μ
private abbrev b := S4StereographicMetric.basis
private abbrev d (f : X → ℝ) (i : Fin 4) (x : X) := fderiv ℝ f x (b i)
private abbrev dc (u : X → ℝ) (i : Fin 4) (x : X) := fderivWithin ℝ u C x (b i)
private abbrev lapC (u : X → ℝ) (x : X) := ∑ i : Fin 4, dc (dc u i) i x
private abbrev N (p : ℝ) (f : X → ℝ) := (eLpNorm f (ep p) μ).toReal
private abbrev W₂ (p : ℝ) (u : X → ℝ) :=
  N p u + (∑ i : Fin 4, N p (dc u i)) + ∑ i : Fin 4, ∑ j : Fin 4, N p (dc (dc u i) j)

private abbrev angle (x y : S) := Real.arccos (inner ℝ (x:X) (y:X))
private abbrev BN (p : ℝ) (h : S → ℝ) :=
  (∫⁻ x : S, ENNReal.ofReal (|h x|^p) ∂σ) +
    ∫⁻ q : S × S, ENNReal.ofReal (|h q.2-h q.1|^p / angle q.1 q.2^(p+2)) ∂σ.prod σ
private abbrev R (p : ℝ) (h : S → ℝ) := (BN p h).toReal ^ (1/p)
private abbrev delta (p : ℝ) (h : S → ℝ) (q : S × S) :=
  (h q.2-h q.1) / angle q.1 q.2^((p+2)/p)
private abbrev moment {α : Type*} [MeasurableSpace α] (ν : Measure α) (p : ℝ) (f : α → ℝ) :=
  ∫⁻ x, ENNReal.ofReal (|f x|^p) ∂ν
private abbrev pairSize (p a c : ℝ) := (a^p+c^p)^(1/p)
private abbrev compatibility : Set G :=
  {g | (∫ x : X, ((WithLp.ofLp g).1 : F) x ∂μ) =
    (∫ x : S, ((WithLp.ofLp g).2 : M) x ∂σ)}

private theorem μ_finite : IsFiniteMeasure μ := by
  constructor
  change (volume : Measure X).restrict B univ < ⊤
  rw [Measure.restrict_apply_univ]
  exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall (0:X) 1).measure_lt_top

private theorem ep_two_le {p : ℝ} (hp : 2 < p) : (2 : ℝ≥0∞) ≤ ep p := by
  have h := ENNReal.ofReal_le_ofReal hp.le
  simpa only [ENNReal.ofReal_ofNat] using h

private theorem ep_one_le {p : ℝ} (hp : 2 < p) : (1 : ℝ≥0∞) ≤ ep p :=
  (by norm_num : (1:ℝ≥0∞) ≤ 2).trans (ep_two_le hp)

private theorem squeeze_zero {f g : ℕ → ℝ≥0∞} (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ n, f n ≤ g n) : Tendsto f atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro d hd
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hg d hd] with n hn
  exact (h n).trans hn

private theorem norm_toReal_zero {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => (f n).toReal) atTop (𝓝 0) := by
  rw [← ENNReal.toReal_zero]
  change Tendsto (ENNReal.toReal ∘ f) atTop (𝓝 ((0:ℝ≥0∞).toReal))
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

private theorem norm_down {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {p q : ℝ≥0∞} (hp : p ≠ ⊤) (hq : 0 < q) (hqp : q ≤ p)
    {f : ℕ → α → ℝ} (ht : Tendsto (fun n => eLpNorm (f n) p ν) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) q ν) atTop (𝓝 0) := by
  let C := ν univ ^ (1 / q.toReal - 1 / p.toReal)
  have hqF : q ≠ ⊤ := ne_top_of_le_ne_top hp hqp
  have hqR : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqF
  have hR : q.toReal ≤ p.toReal := ENNReal.toReal_mono hp hqp
  have hExp : 0 ≤ 1 / q.toReal - 1 / p.toReal :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one hqR hR)
  have hC : C ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hExp (measure_ne_top _ _)).ne
  have hB : Tendsto (fun n => eLpNorm (f n) p ν * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using (ENNReal.Tendsto.mul_const ht (Or.inr hC))
  exact squeeze_zero hB (fun _ => eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hqp hq)

private theorem norm_root {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {p : ℝ} (hp : 0 < p) {f : α → ℝ} (hf : AEStronglyMeasurable f ν) :
    eLpNorm f (ep p) ν = (moment ν p f)^(1/p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := ν) (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf,ENNReal.toReal_ofReal hp.le]
  have h (x : α) : ‖f x‖ₑ ^ p = ENNReal.ofReal (|f x|^p) := by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f x)) hp.le
  simp only [moment,h]

private theorem moment_eq_norm {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {p : ℝ} (hp : 0 < p) {f : α → ℝ} (hf : AEStronglyMeasurable f ν) :
    moment ν p f = (eLpNorm f (ep p) ν)^p := by
  rw [norm_root ν hp hf,← ENNReal.rpow_mul,one_div_mul_cancel hp.ne',ENNReal.rpow_one]

private theorem delta_meas {p : ℝ} {g : S → ℝ} (hg : Measurable g) : Measurable (delta p g) := by
  apply (hg.comp measurable_snd |>.sub (hg.comp measurable_fst)).div
  have hA : Continuous (fun q : S × S => angle q.1 q.2) :=
    Real.continuous_arccos.comp ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd))
  have hr : Measurable (fun a : ℝ => a^((p+2)/p)) := by fun_prop
  exact hr.comp hA.measurable

private theorem delta_sub (p : ℝ) (g h : S → ℝ) :
    delta p (g-h) = delta p g - delta p h := by
  funext q
  simp only [delta,Pi.sub_apply,sub_div]
  ring

private theorem norm_moments {p : ℝ} (hp : 0 < p) (g : S → ℝ) :
    BN p g = moment σ p g + moment (σ.prod σ) p (delta p g) := by
  apply congrArg (fun x : ℝ≥0∞ => moment σ p g + x)
  apply lintegral_congr
  intro q
  have hd : 0 ≤ angle q.1 q.2 := Real.arccos_nonneg _
  unfold delta
  rw [abs_div,abs_of_nonneg (Real.rpow_nonneg hd _),Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hd _),
    ← Real.rpow_mul hd,div_mul_cancel₀ _ hp.ne']

private theorem lp_of_moment {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {p : ℝ} (hp : 0 < p) {f : α → ℝ} (hf : Measurable f)
    (h : moment ν p f < ⊤) : MemLp f (ep p) ν := by
  change eLpNorm f (ep p) ν < ⊤
  rw [norm_root ν hp hf.aestronglyMeasurable]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) h.ne

private theorem split_BN {p : ℝ} (hp : 0 < p) {g : S → ℝ} (hg : Measurable g)
    (hFin : BN p g < ⊤) : MemLp g (ep p) σ ∧ MemLp (delta p g) (ep p) (σ.prod σ) := by
  rw [norm_moments hp g] at hFin
  exact ⟨lp_of_moment σ hp hg (ENNReal.add_lt_top.1 hFin).1,
    lp_of_moment _ hp (delta_meas hg) (ENNReal.add_lt_top.1 hFin).2⟩

private theorem real_size_BN {p : ℝ} (hp : 0 < p) {g : S → ℝ}
    (hg : Measurable g) (h₀ : MemLp g (ep p) σ) (h₁ : MemLp (delta p g) (ep p) (σ.prod σ)) :
    BN p g < ⊤ ∧ R p g = pairSize p (eLpNorm g (ep p) σ).toReal
      (eLpNorm (delta p g) (ep p) (σ.prod σ)).toReal := by
  rw [show R p g = (BN p g).toReal^(1/p) from rfl]
  rw [norm_moments hp g,moment_eq_norm σ hp hg.aestronglyMeasurable,
    moment_eq_norm _ hp (delta_meas hg).aestronglyMeasurable]
  have h₀F : eLpNorm g (ep p) σ ^ p < ⊤ := ENNReal.rpow_lt_top_of_nonneg hp.le h₀.eLpNorm_ne_top
  have h₁F : eLpNorm (delta p g) (ep p) (σ.prod σ) ^ p < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg hp.le h₁.eLpNorm_ne_top
  exact ⟨ENNReal.add_lt_top.2 ⟨h₀F,h₁F⟩, by
    rw [ENNReal.toReal_add h₀F.ne h₁F.ne,← ENNReal.toReal_rpow,← ENNReal.toReal_rpow]⟩

private theorem root_tendsto {α : Type*} [MeasurableSpace α] (ν : Measure α) {p : ℝ} (hp : 0 < p)
    {f : ℕ → α → ℝ} (hf : ∀ n, Measurable (f n))
    (ht : Tendsto (fun n => moment ν p (f n)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) (ep p) ν) atTop (𝓝 0) := by
  let P (e : ℝ≥0∞) := e^(1/p)
  have hP : Continuous P := ENNReal.continuous_rpow_const
  have hP0 : P 0 = 0 := ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)
  rw [← hP0]
  exact ((hP.tendsto 0).comp ht).congr (fun n => (norm_root ν hp (hf n).aestronglyMeasurable).symm)

private theorem toLp_tendsto {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, MemLp (f n) q ν)
    {a : Lp ℝ q ν} (ha : (a : α → ℝ) =ᵐ[ν] g)
    (ht : Tendsto (fun n => eLpNorm (f n-g) q ν) atTop (𝓝 0)) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.2
  intro r hr
  filter_upwards [(norm_toReal_zero ht).eventually (gt_mem_nhds hr)] with n hn
  rwa [Lp.dist_def,eLpNorm_congr_ae ((hf n).coeFn_toLp.sub ha)]

private theorem Lp_diff_zero {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {f : ℕ → Lp ℝ q ν} {g : Lp ℝ q ν}
    (h : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => eLpNorm ((f n : α → ℝ)-(g : α → ℝ)) q ν) atTop (𝓝 0) := by
  have he := (continuous_edist.tendsto (g,g)).comp (h.prodMk_nhds tendsto_const_nhds)
  simpa only [Function.comp_def,edist_self,Lp.edist_def] using he

private theorem pairSize_tendsto {ι : Type*} {l : Filter ι} {a c : ι → ℝ} {x y p : ℝ}
    (hp : 0 < p) (ha : Tendsto a l (𝓝 x)) (hc : Tendsto c l (𝓝 y)) :
    Tendsto (fun i => pairSize p (a i) (c i)) l (𝓝 (pairSize p x y)) := by
  have hR : Continuous (fun q : ℝ × ℝ => pairSize p q.1 q.2) :=
    (Real.continuous_rpow_const (one_div_nonneg.mpr hp.le)).comp
      (((Real.continuous_rpow_const hp.le).comp continuous_fst).add
        ((Real.continuous_rpow_const hp.le).comp continuous_snd))
  exact (hR.tendsto (x,y)).comp (ha.prodMk_nhds hc)

private theorem body_controls {p : ℝ} (hp : 2 < p) {f : X → ℝ} (hf : MemLp f (ep p) μ)
    {fN : ℕ → X → ℝ} (hN : ∀ n, MemLp (fN n) (ep p) μ)
    (ht : Tendsto (fun n => eLpNorm (fN n-f) (ep p) μ) atTop (𝓝 0)) :
    Tendsto (fun q : ℕ × ℕ => N p (fN q.1 - fN q.2)) atTop (𝓝 0) ∧
    Tendsto (fun n => N p (fN n)) atTop (𝓝 (N p f)) := by
  let _ : Fact (1 ≤ ep p) := ⟨ep_one_le hp⟩
  let s (n : ℕ) := (hN n).toLp (fN n)
  have hT : Tendsto s atTop (𝓝 (hf.toLp f)) := toLp_tendsto hN hf.coeFn_toLp ht
  constructor
  · apply (cauchySeq_iff_tendsto_dist_atTop_0.1 hT.cauchySeq).congr
    intro q
    rw [Lp.dist_def,eLpNorm_congr_ae ((hN q.1).coeFn_toLp.sub (hN q.2).coeFn_toLp)]
  · have h := hT.norm
    simpa only [s,Lp.norm_toLp] using h

private theorem boundary_controls {p : ℝ} (hp : 2 < p) {g : S → ℝ} (hg : Measurable g)
    (hFin : BN p g < ⊤) {gN : ℕ → S → ℝ} (hN : ∀ n, Measurable (gN n))
    (hFinN : ∀ n, BN p (gN n) < ⊤)
    (ht : Tendsto (fun n => BN p (gN n-g)) atTop (𝓝 0)) :
    (∀ n m, BN p (gN n-gN m) < ⊤) ∧
    Tendsto (fun q : ℕ × ℕ => R p (gN q.1 - gN q.2)) atTop (𝓝 0) ∧
    Tendsto (fun n => R p (gN n)) atTop (𝓝 (R p g)) := by
  let _ : Fact (1 ≤ ep p) := ⟨ep_one_le hp⟩
  have hp0 : 0 < p := by linarith
  obtain ⟨h₀,h₁⟩ := split_BN hp0 hg hFin
  have hs₀ (n : ℕ) : MemLp (gN n) (ep p) σ := (split_BN hp0 (hN n) (hFinN n)).1
  have hs₁ (n : ℕ) : MemLp (delta p (gN n)) (ep p) (σ.prod σ) :=
    (split_BN hp0 (hN n) (hFinN n)).2
  have ht₀ : Tendsto (fun n => eLpNorm (gN n-g) (ep p) σ) atTop (𝓝 0) :=
    root_tendsto σ hp0 (fun n => (hN n).sub hg)
      (squeeze_zero ht (fun n => by rw [norm_moments hp0]; exact le_self_add))
  have ht₁ : Tendsto (fun n => eLpNorm (delta p (gN n)-delta p g) (ep p) (σ.prod σ)) atTop (𝓝 0) := by
    simp_rw [← delta_sub]
    exact root_tendsto _ hp0 (fun n => delta_meas ((hN n).sub hg))
      (squeeze_zero ht (fun n => by rw [norm_moments hp0]; exact le_add_self))
  let s₀ (n : ℕ) := (hs₀ n).toLp (gN n)
  let s₁ (n : ℕ) := (hs₁ n).toLp (delta p (gN n))
  have hsT₀ : Tendsto s₀ atTop (𝓝 (h₀.toLp g)) := toLp_tendsto hs₀ h₀.coeFn_toLp ht₀
  have hsT₁ : Tendsto s₁ atTop (𝓝 (h₁.toLp (delta p g))) := toLp_tendsto hs₁ h₁.coeFn_toLp ht₁
  have hDiff (n m : ℕ) : BN p (gN n-gN m) < ⊤ ∧ R p (gN n-gN m) =
      pairSize p (dist (s₀ n) (s₀ m)) (dist (s₁ n) (s₁ m)) := by
    have hm₀ := (hs₀ n).sub (hs₀ m)
    have hm₁ : MemLp (delta p (gN n-gN m)) (ep p) (σ.prod σ) := by
      rw [delta_sub]
      exact (hs₁ n).sub (hs₁ m)
    obtain ⟨hf,he⟩ := real_size_BN hp0 ((hN n).sub (hN m)) hm₀ hm₁
    refine ⟨hf,?_⟩
    rw [he,delta_sub,Lp.dist_def,Lp.dist_def,
      eLpNorm_congr_ae ((hs₀ n).coeFn_toLp.sub (hs₀ m).coeFn_toLp),
      eLpNorm_congr_ae ((hs₁ n).coeFn_toLp.sub (hs₁ m).coeFn_toLp)]
  refine ⟨fun n m => (hDiff n m).1,?_,?_⟩
  · have hT := pairSize_tendsto hp0 (cauchySeq_iff_tendsto_dist_atTop_0.1 hsT₀.cauchySeq)
      (cauchySeq_iff_tendsto_dist_atTop_0.1 hsT₁.cauchySeq)
    have hz : pairSize p 0 0 = 0 := by simp only [pairSize,Real.zero_rpow hp0.ne',add_zero,Real.zero_rpow (one_div_ne_zero hp0.ne')]
    rw [hz] at hT
    exact hT.congr (fun q => (hDiff q.1 q.2).2.symm)
  · have hA₀ : Tendsto (fun n => (eLpNorm (gN n) (ep p) σ).toReal) atTop
        (𝓝 (eLpNorm g (ep p) σ).toReal) := by simpa only [s₀,Lp.norm_toLp] using hsT₀.norm
    have hA₁ : Tendsto (fun n => (eLpNorm (delta p (gN n)) (ep p) (σ.prod σ)).toReal) atTop
        (𝓝 (eLpNorm (delta p g) (ep p) (σ.prod σ)).toReal) := by simpa only [s₁,Lp.norm_toLp] using hsT₁.norm
    rw [(real_size_BN hp0 hg h₀ h₁).2]
    exact (pairSize_tendsto hp0 hA₀ hA₁).congr
      (fun n => (real_size_BN hp0 (hN n) (hs₀ n) (hs₁ n)).2.symm)

run_cmd recordBoundary "THE_TWO_EXACT_ANGULAR_CHANNELS_AND_PHYSICAL_LP_NORMS_RETAIN_THEIR_LIMITS"


private theorem ball_ae : ∀ᵐ x ∂μ, x ∈ B := ae_restrict_mem isOpen_ball.measurableSet
private theorem closed_ae : ∀ᵐ x ∂μ, x ∈ C := ball_ae.mono (fun _ hx => ball_subset_closedBall hx)

private theorem closed_unique : UniqueDiffOn ℝ C := by
  apply uniqueDiffOn_convex (convex_closedBall (0:X) 1)
  exact ⟨0, Metric.ball_subset_interior_closedBall (by simp)⟩

private theorem eqOn_closed {u v : X → ℝ} (hu : ContinuousOn u C) (hv : ContinuousOn v C)
    (h : u =ᵐ[μ] v) : EqOn u v C := by
  have he : EqOn u v B := Measure.eqOn_open_of_ae_eq h isOpen_ball
    (hu.mono ball_subset_closedBall) (hv.mono ball_subset_closedBall)
  exact he.of_subset_closure hu hv ball_subset_closedBall (by rw [closure_ball (0:X) one_ne_zero])

private theorem dc_congr {u v : X → ℝ} (h : EqOn u v C) (i : Fin 4) :
    EqOn (dc u i) (dc v i) C := fun _x hx =>
  congrArg (fun A : X →L[ℝ] ℝ => A (b i)) (fderivWithin_congr' h hx)

private theorem dc_smooth {u : X → ℝ} (hu : ContDiffOn ℝ ∞ u C) (i : Fin 4) :
    ContDiffOn ℝ ∞ (dc u i) C :=
  (hu.fderivWithin closed_unique (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem dc_sub {u v : X → ℝ}
    (hu : ContDiffOn ℝ ∞ u C) (hv : ContDiffOn ℝ ∞ v C) (i : Fin 4) :
    EqOn (dc (u-v) i) (dc u i - dc v i) C := by
  intro x hx
  have hu' := hu.differentiableOn (by simp) x hx
  have hv' := hv.differentiableOn (by simp) x hx
  change fderivWithin ℝ (u-v) C x (b i) = _
  rw [(hu'.hasFDerivWithinAt.sub hv'.hasFDerivWithinAt).fderivWithin (closed_unique x hx)]
  rfl

private theorem dd_sub {u v : X → ℝ} (hu : ContDiffOn ℝ ∞ u C)
    (hv : ContDiffOn ℝ ∞ v C) (i j : Fin 4) :
    EqOn (dc (dc (u-v) i) j) (dc (dc u i) j - dc (dc v i) j) C :=
  (dc_congr (dc_sub hu hv i) j).trans (dc_sub (dc_smooth hu i) (dc_smooth hv i) j)

private theorem mul_integrable_of_local {f ψ : X → ℝ} (hf : ContinuousOn f B)
    (hc : Continuous ψ) (hComp : HasCompactSupport ψ) (hSupp : tsupport ψ ⊆ B) :
    Integrable (fun x => f x * ψ x) (volume : Measure X) := by
  have h : Continuous (fun x => f x * ψ x) := continuous_iff_continuousAt.mpr fun x => by
    by_cases hx : x ∈ B
    · have he : ContinuousAt f x := hf.continuousAt (isOpen_ball.mem_nhds hx)
      exact he.mul hc.continuousAt
    · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds
        (show x ∉ tsupport ψ from fun hs => hx (hSupp hs))] with y hy
      have he := image_eq_zero_of_notMem_tsupport hy
      rw [he,mul_zero]
  exact h.integrable_of_hasCompactSupport hComp.mul_left

private theorem mul_on_ball_integral {f ψ : X → ℝ} (hSupp : tsupport ψ ⊆ B) :
    (∫ x, f x * ψ x ∂μ) = ∫ x, f x * ψ x ∂(volume : Measure X) :=
  setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (hSupp hs)),mul_zero])

private theorem weak_hess_of_contDiffOn {u : X → ℝ} (hu : ContDiffOn ℝ ∞ u C)
    (i j : Fin 4) {ψ : X → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hK : HasCompactSupport ψ)
    (hSupp : tsupport ψ ⊆ B) :
    (∫ x, dc (dc u i) j x * ψ x ∂μ) = -(∫ x, dc u i x * d ψ j x ∂μ) := by
  have hg : ContDiffOn ℝ ∞ (dc u i) C := dc_smooth hu i
  have hG := hg.continuousOn.mono (show B ⊆ C from ball_subset_closedBall)
  have hdG := (dc_smooth hg j).continuousOn.mono (show B ⊆ C from ball_subset_closedBall)
  have hdψ : ContDiff ℝ ∞ (d ψ j) :=
    (contDiff_infty_iff_fderiv.mp hψ).2.clm_apply contDiff_const
  have hdK : HasCompactSupport (d ψ j) := HasCompactSupport.fderiv_apply ℝ hK (b j)
  have hdSupp : tsupport (d ψ j) ⊆ B := (tsupport_fderiv_apply_subset ℝ (b j)).trans hSupp
  have hDiff (x : X) (hx : x ∈ tsupport ψ) :
      HasFDerivAt (dc u i) (fderivWithin ℝ (dc u i) C x) x := by
    have hxB : x ∈ B := hSupp hx
    have h := hg.differentiableOn (by simp) x (ball_subset_closedBall hxB)
    exact h.hasFDerivWithinAt.hasFDerivAt (mem_of_superset (isOpen_ball.mem_nhds hxB) ball_subset_closedBall)
  have hClass : (∫ x, dc u i x * d ψ j x ∂(volume : Measure X)) =
      -(∫ x, dc (dc u i) j x * ψ x ∂(volume : Measure X)) :=
    integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
      (μ := (volume : Measure X)) (B := ContinuousLinearMap.mul ℝ ℝ) (v := b j)
      (mul_integrable_of_local hdG hψ.continuous hK hSupp)
      (mul_integrable_of_local hG hdψ.continuous hdK hdSupp)
      (mul_integrable_of_local hG hψ.continuous hK hSupp)
      hDiff (fun x _ => (hψ.differentiable (by simp) x).hasFDerivAt)
  rw [mul_on_ball_integral hSupp,mul_on_ball_integral hdSupp,hClass,neg_neg]

run_cmd recordBoundary "ACTUAL_CONTINUOUS_REPRESENTATIVES_AND_ORIGINAL_COMPACT_TEST_HESSIAN_IDENTITY"


private abbrev Index := Fin 5 ⊕ (Fin 4 × Fin 4)

private def jet (u : X → ℝ) : Index → X → ℝ :=
  Sum.elim (Fin.cases u (dc u)) (fun k : Fin 4 × Fin 4 => dc (dc u k.1) k.2)

private theorem fold_W₂ (p : ℝ) (u : X → ℝ) :
    (∑ k : Index, N p (jet u k)) = W₂ p u := by
  rw [Fintype.sum_sum_type,Fin.sum_univ_succ,Fintype.sum_prod_type]
  rfl

private theorem jet_difference {u v z : X → ℝ} (hu : ContDiffOn ℝ ∞ u C) (hv : ContDiffOn ℝ ∞ v C)
    (hz : ContDiffOn ℝ ∞ z C) (he : z =ᵐ[μ] u-v) (k : Index) :
    jet z k =ᵐ[μ] jet u k - jet v k := by
  have hC := eqOn_closed hz.continuousOn (hu.sub hv).continuousOn he
  cases k with
  | inl k =>
    refine Fin.cases he (fun i => ?_) k
    exact closed_ae.mono ((dc_congr hC i).trans (dc_sub hu hv i))
  | inr k =>
    rcases k with ⟨i,j⟩
    exact closed_ae.mono ((dc_congr (dc_congr hC i) j).trans (dd_sub hu hv i j))

private structure SmoothRead (p K : ℝ) (a : A) (f g u : X → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ u C
  read : ∀ k : Fin 5, ((a k : F) : X → ℝ) =ᵐ[μ] jet u (.inl k)
  poisson : EqOn (lapC u) f C
  mem : ∀ k : Index, MemLp (jet u k) (ep p) μ
  bound : W₂ p u ≤ K*(N p f + R p (fun x : S => g (x:X)))

private abbrev Supply (p K : ℝ) {H : Submodule ℝ A} {avg : H →L[ℝ] ℝ} {P : Submodule ℝ G}
    (inv : P →L[ℝ] LinearMap.ker avg.toLinearMap) :=
  ∀ (d₀ : P) (f g : X → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    BN p (fun x : S => g (x:X)) < ⊤ →
    (((WithLp.ofLp d₀.val).1 : F) : X → ℝ) =ᵐ[μ] f →
    (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ] (fun x : S => g (x:X)) →
    ∃ u : X → ℝ, SmoothRead p K (inv d₀).val.val f g u

private theorem sum_dist_control {p K : ℝ} (hp : 2 < p) {H : Submodule ℝ A} {avg : H →L[ℝ] ℝ}
    {P : Submodule ℝ G} {inv : P →L[ℝ] LinearMap.ker avg.toLinearMap}
    (hSupply : Supply p K inv) {D : ℕ → P} {fN hN u : ℕ → X → ℝ}
    (hF : ∀ n, ContDiff ℝ ∞ (fN n)) (hG : ∀ n, ContDiff ℝ ∞ (hN n))
    (hFRead : ∀ n, (((WithLp.ofLp (D n).val).1 : F) : X → ℝ) =ᵐ[μ] fN n)
    (hGRead : ∀ n, (((WithLp.ofLp (D n).val).2 : M) : S → ℝ) =ᵐ[σ] (fun x : S => hN n (x:X)))
    (hDiff : ∀ n m, BN p (fun x : S => hN n (x:X)-hN m (x:X)) < ⊤)
    (hu : ∀ n, SmoothRead p K (inv (D n)).val.val (fN n) (hN n) (u n)) :
    let s := fun (n : ℕ) (k : Index) => ((hu n).mem k).toLp (jet (u n) k);
    let _ : Fact (1 ≤ ep p) := ⟨ep_one_le hp⟩;
    ∀ n m, (∑ k : Index, dist (s n k) (s m k)) ≤
      K*(N p (fN n-fN m) + R p (fun x : S => hN n (x:X)-hN m (x:X))) := by
  intro s hFact n m
  have hf : (((WithLp.ofLp (D n-D m).val).1 : F) : X → ℝ) =ᵐ[μ] fN n-fN m :=
    (Lp.coeFn_sub _ _).trans ((hFRead n).sub (hFRead m))
  have hg : (((WithLp.ofLp (D n-D m).val).2 : M) : S → ℝ) =ᵐ[σ]
      (fun x : S => (hN n-hN m) (x:X)) :=
    (Lp.coeFn_sub _ _).trans ((hGRead n).sub (hGRead m))
  obtain ⟨z,hz⟩ := hSupply (D n-D m) (fN n-fN m) (hN n-hN m)
    ((hF n).sub (hF m)) ((hG n).sub (hG m)) (hDiff n m) hf hg
  have hInv : (inv (D n-D m)).val.val 0 =
      (inv (D n)).val.val 0 - (inv (D m)).val.val 0 := by
    rw [map_sub]
    rfl
  have hState : (((inv (D n-D m)).val.val 0 : F) : X → ℝ) =ᵐ[μ] u n-u m := by
    rw [hInv]
    exact (Lp.coeFn_sub _ _).trans (((hu n).read 0).sub ((hu m).read 0))
  have he : z =ᵐ[μ] u n-u m := (hz.read 0).symm.trans hState
  have hJet (k : Index) : dist (s n k) (s m k) = N p (jet z k) := by
    have hSub := ((hu n).mem k).coeFn_toLp.sub ((hu m).mem k).coeFn_toLp
    have hEq := hSub.trans (jet_difference (hu n).smooth (hu m).smooth hz.smooth he k).symm
    rw [Lp.dist_def,eLpNorm_congr_ae hEq]
  calc
    _ = ∑ k : Index, N p (jet z k) := Finset.sum_congr rfl (fun k _ => hJet k)
    _ = W₂ p z := fold_W₂ p z
    _ ≤ _ := hz.bound

private theorem all_jets_converge {p : ℝ} [Fact (1 ≤ ep p)] {s : ℕ → Index → Jp p}
    {error : ℕ × ℕ → ℝ} (ht : Tendsto error atTop (𝓝 0))
    (hD : ∀ n m, (∑ k : Index, dist (s n k) (s m k)) ≤ error (n,m)) :
    ∃ a : Index → Jp p, ∀ k, Tendsto (fun n => s n k) atTop (𝓝 (a k)) := by
  classical
  have hOne (k : Index) : ∃ a : Jp p, Tendsto (fun n => s n k) atTop (𝓝 a) := by
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_iff_tendsto_dist_atTop_0.2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · exact Eventually.of_forall (fun q : ℕ × ℕ => show 0 ≤ dist (s q.1 k) (s q.2 k) from dist_nonneg)
    · refine Eventually.of_forall (fun q : ℕ × ℕ => ?_)
      exact (Finset.single_le_sum (f := fun j : Index => dist (s q.1 j) (s q.2 j))
        (fun _ _ => dist_nonneg) (Finset.mem_univ k)).trans (hD q.1 q.2)
  choose a ha using hOne
  exact ⟨a,ha⟩

run_cmd recordBoundary "THE_SAME_SMOOTH_INVERSE_DIFFERENCES_CONTROL_ALL_TWENTY_ONE_FOLDED_JETS"


private def inL2 {p : ℝ} (hp : 2 < p) (u : Jp p) : F := by
  let _ : IsFiniteMeasure μ := μ_finite
  exact ((Lp.memLp u).mono_exponent (ep_two_le hp)).toLp (u : X → ℝ)

private theorem inL2_read {p : ℝ} (hp : 2 < p) (u : Jp p) :
    ((inL2 hp u : F) : X → ℝ) =ᵐ[μ] (u : X → ℝ) := by
  unfold inL2
  exact MemLp.coeFn_toLp _

private theorem inL2_tendsto {p : ℝ} (hp : 2 < p) [Fact (1 ≤ ep p)] {s : ℕ → Jp p} {a : Jp p}
    (ht : Tendsto s atTop (𝓝 a)) :
    Tendsto (fun n => inL2 hp (s n)) atTop (𝓝 (inL2 hp a)) := by
  let _ : IsFiniteMeasure μ := μ_finite
  have he := norm_down μ ENNReal.ofReal_ne_top (by norm_num : (0:ℝ≥0∞)<2) (ep_two_le hp) (Lp_diff_zero ht)
  apply Metric.tendsto_nhds.2
  intro r hr
  filter_upwards [(norm_toReal_zero he).eventually (gt_mem_nhds hr)] with n hn
  rwa [Lp.dist_def,eLpNorm_congr_ae ((inL2_read hp (s n)).sub (inL2_read hp a))]

private theorem pairing_eq (u v : F) {f g : X → ℝ}
    (hf : (u : X → ℝ) =ᵐ[μ] f) (hg : (v : X → ℝ) =ᵐ[μ] g) :
    inner ℝ u v = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply',conj_trivial]
  exact integral_congr_ae (hf.mul hg)

private theorem pairing_tendsto {s : ℕ → F} {a : F} (ht : Tendsto s atTop (𝓝 a))
    {fN : ℕ → X → ℝ} {f ψ : X → ℝ} (hReadN : ∀ n, (s n : X → ℝ) =ᵐ[μ] fN n)
    (hRead : (a : X → ℝ) =ᵐ[μ] f) (hψ : MemLp ψ 2 μ) :
    Tendsto (fun n => ∫ x, fN n x * ψ x ∂μ) atTop (𝓝 (∫ x, f x * ψ x ∂μ)) := by
  let z := hψ.toLp ψ
  have hc : Continuous (fun w : F => inner ℝ w z) := continuous_id.inner continuous_const
  rw [← pairing_eq a z hRead hψ.coeFn_toLp]
  exact ((hc.tendsto a).comp ht).congr (fun n => pairing_eq (s n) z (hReadN n) hψ.coeFn_toLp)

private theorem source_coordinates_tendsto {H : Submodule ℝ A} {avg : H →L[ℝ] ℝ}
    {P : Submodule ℝ G} (inv : P →L[ℝ] LinearMap.ker avg.toLinearMap) {D : ℕ → P} {data : P}
    (hDataT : Tendsto D atTop (𝓝 data)) (j : Fin 5) :
    Tendsto (fun n => (inv (D n)).val.val j) atTop (𝓝 ((inv data).val.val j)) := by
  have hOuter : Continuous (fun a : LinearMap.ker avg.toLinearMap => (a.val : H)) :=
    continuous_subtype_val
  have hInner : Continuous (fun a : H => (a.val : A)) := continuous_subtype_val
  have hEval : Continuous (fun a : A => a j) := PiLp.continuous_apply 2 (fun _ : Fin 5 => F) j
  have hc : Continuous (fun a : LinearMap.ker avg.toLinearMap => a.val.val j) :=
    hEval.comp (hInner.comp hOuter)
  exact (hc.tendsto (inv data)).comp ((inv.continuous.tendsto data).comp hDataT)

private theorem bulk_tendsto {P : Submodule ℝ G} {D : ℕ → P} {data : P}
    (hDataT : Tendsto D atTop (𝓝 data)) :
    Tendsto (fun n => (WithLp.ofLp (D n).val).1) atTop (𝓝 ((WithLp.ofLp data.val).1)) := by
  have hc : Continuous (fun a : P => (WithLp.ofLp a.val).1) :=
    (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 F M)).comp continuous_subtype_val
  exact (hc.tendsto data).comp hDataT

private theorem pass_to_weak_hessian {p K : ℝ} (hp : 2 < p) [Fact (1 ≤ ep p)]
    {H : Submodule ℝ A} {avg : H →L[ℝ] ℝ} {P : Submodule ℝ G}
    {inv : P →L[ℝ] LinearMap.ker avg.toLinearMap} {D : ℕ → P} {data : P}
    {fN hN u : ℕ → X → ℝ} (hu : ∀ n, SmoothRead p K (inv (D n)).val.val (fN n) (hN n) (u n))
    (hFRead : ∀ n, (((WithLp.ofLp (D n).val).1 : F) : X → ℝ) =ᵐ[μ] fN n)
    (hDataT : Tendsto D atTop (𝓝 data)) {a : Index → Jp p}
    (hA : ∀ k, Tendsto (fun n => ((hu n).mem k).toLp (jet (u n) k)) atTop (𝓝 (a k))) :
    (∀ j : Fin 5, (a (.inl j) : X → ℝ) =ᵐ[μ] (((inv data).val.val j : F) : X → ℝ)) ∧
    (∀ i j : Fin 4, ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      (∫ x, a (.inr (i,j)) x * ψ x ∂μ) = -(∫ x, a (.inl i.succ) x * d ψ j x ∂μ)) ∧
    (∀ᵐ x ∂μ, (∑ i : Fin 4, a (.inr (i,i)) x) = ((WithLp.ofLp data.val).1 : F) x) := by
  let z (n : ℕ) (k : Index) : F := inL2 hp (((hu n).mem k).toLp (jet (u n) k))
  let a₂ (k : Index) : F := inL2 hp (a k)
  have hT (k : Index) : Tendsto (fun n => z n k) atTop (𝓝 (a₂ k)) := inL2_tendsto hp (hA k)
  have hz (n : ℕ) (k : Index) : (z n k : X → ℝ) =ᵐ[μ] jet (u n) k :=
    (inL2_read hp _).trans ((hu n).mem k).coeFn_toLp
  refine ⟨?_,?_,?_⟩
  · intro j
    have he (n : ℕ) : z n (.inl j) = (inv (D n)).val.val j :=
      Lp.ext ((hz n (.inl j)).trans ((hu n).read j).symm)
    have hJ := tendsto_nhds_unique (hT (.inl j))
      ((source_coordinates_tendsto inv hDataT j).congr (fun n => (he n).symm))
    have hRead : (a₂ (.inl j) : X → ℝ) =ᵐ[μ] (a (.inl j) : X → ℝ) := inL2_read hp _
    rw [hJ] at hRead
    exact hRead.symm
  · intro i j ψ hψ hκ hSupp
    have hψL : MemLp ψ 2 μ := hψ.continuous.memLp_of_hasCompactSupport hκ
    have hdL : MemLp (d ψ j) 2 μ :=
      (((contDiff_infty_iff_fderiv.mp hψ).2).clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
        (hκ.fderiv_apply ℝ (b j))
    have hl := pairing_tendsto (hT (.inr (i,j))) (fun n => hz n (.inr (i,j)))
      (inL2_read hp (a (.inr (i,j)))) hψL
    have hr := pairing_tendsto (hT (.inl i.succ)) (fun n => hz n (.inl i.succ))
      (inL2_read hp (a (.inl i.succ))) hdL
    exact tendsto_nhds_unique hl
      (hr.neg.congr (fun n => (weak_hess_of_contDiffOn (hu n).smooth i j hψ hκ hSupp).symm))
  · have hs (n : ℕ) : (∑ i : Fin 4, z n (.inr (i,i))) = (WithLp.ofLp (D n).val).1 := by
      apply Lp.ext
      refine (show ((∑ i : Fin 4, z n (.inr (i,i)) : F) : X → ℝ) =ᵐ[μ] fN n from ?_).trans (hFRead n).symm
      have hAll := ae_all_iff.2 (fun i : Fin 4 => hz n (.inr (i,i)))
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin 4 => z n (.inr (i,i))), hAll, closed_ae] with x hsum hEach hx
      calc
        _ = ∑ i : Fin 4, z n (.inr (i,i)) x := hsum
        _ = lapC (u n) x := Finset.sum_congr rfl (fun i _ => hEach i)
        _ = fN n x := (hu n).poisson hx
    have hS := tendsto_finsetSum Finset.univ (fun i : Fin 4 => fun _ => hT (.inr (i,i)))
    have hP := tendsto_nhds_unique hS ((bulk_tendsto hDataT).congr (fun n => (hs n).symm))
    have hAll := ae_all_iff.2 (fun i : Fin 4 => inL2_read hp (a (.inr (i,i))))
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin 4 => a₂ (.inr (i,i))), hAll] with x hsum hEach
    calc
      _ = ∑ i : Fin 4, a₂ (.inr (i,i)) x := Finset.sum_congr rfl (fun i _ => (hEach i).symm)
      _ = (∑ i : Fin 4, a₂ (.inr (i,i))) x := hsum.symm
      _ = _ := congrArg (fun c : F => c x) hP

run_cmd recordBoundary "SAME_L2_SOLUTION_AND_SIGNED_POISSON_ARE_THE_LIMITS_OF_THE_ACTUAL_SMOOTH_JETS"

private theorem bound_of_limit {p K : ℝ} [Fact (1 ≤ ep p)]
    {u fN hN : ℕ → X → ℝ} {f : X → ℝ} {h : S → ℝ} {a : Index → Jp p}
    (hm : ∀ n k, MemLp (jet (u n) k) (ep p) μ)
    (hB : ∀ n, W₂ p (u n) ≤ K*(N p (fN n) + R p (fun x : S => hN n (x:X))))
    (hA : ∀ k, Tendsto (fun n => (hm n k).toLp (jet (u n) k)) atTop (𝓝 (a k)))
    (hf : Tendsto (fun n => N p (fN n)) atTop (𝓝 (N p f)))
    (hh : Tendsto (fun n => R p (fun x : S => hN n (x:X))) atTop (𝓝 (R p h))) :
    N p (fun x => a (.inl 0) x) + (∑ i : Fin 4, N p (fun x => a (.inl i.succ) x)) +
      (∑ i : Fin 4, ∑ j : Fin 4, N p (fun x => a (.inr (i,j)) x)) ≤ K*(N p f+R p h) := by
  have hW : Tendsto (fun n => W₂ p (u n)) atTop (𝓝 (∑ k : Index, ‖a k‖)) := by
    refine (tendsto_finsetSum Finset.univ (fun k : Index => fun _ => (hA k).norm)).congr (fun n => ?_)
    simpa only [Lp.norm_toLp] using fold_W₂ p (u n)
  have hLip := le_of_tendsto_of_tendsto' hW ((hf.add hh).const_mul K) hB
  simpa only [Lp.norm_def,Fintype.sum_sum_type,Fin.sum_univ_succ,Fintype.sum_prod_type] using hLip

private theorem general_result {p K : ℝ} (hp : 2 < p) {H : Submodule ℝ A} {avg : H →L[ℝ] ℝ}
    {P : Submodule ℝ G} (hP : (P : Set G) = compatibility) {inv : P →L[ℝ] LinearMap.ker avg.toLinearMap}
    (hSupply : Supply p K inv) (data : P) (h : S → ℝ) :
    let f : X → ℝ := (WithLp.ofLp data.val).1;
    MemLp f (ep p) μ → Measurable h → BN p h < ⊤ →
    (((WithLp.ofLp data.val).2 : M) : S → ℝ) =ᵐ[σ] h →
    let u := (inv data).val;
    ∃ (U₀ : Jp p) (U₁ : Fin 4 → Jp p) (U₂ : Fin 4 → Fin 4 → Jp p),
      (fun x => U₀ x) =ᵐ[μ] ((u.val 0 : F) : X → ℝ) ∧
      (∀ i : Fin 4, (fun x => U₁ i x) =ᵐ[μ] ((u.val i.succ : F) : X → ℝ)) ∧
      (∀ i j : Fin 4, ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
        (∫ x, U₂ i j x * ψ x ∂μ) = -(∫ x, U₁ i x * d ψ j x ∂μ)) ∧
      (∀ᵐ x ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
      N p (fun x => U₀ x) + (∑ i : Fin 4, N p (fun x => U₁ i x)) +
        (∑ i : Fin 4, ∑ j : Fin 4, N p (fun x => U₂ i j x)) ≤ K*(N p f+R p h) := by
  intro f hf hh hFin hRead u
  let _ : Fact (1 ≤ ep p) := ⟨ep_one_le hp⟩
  obtain ⟨f₀,hN,hAll,_,hTF,hTG,D,hDataRead,hDataT⟩ :=
    OriginalUnitBallCompatibleNeumannDataHasActualSmoothApproximants.the_same_compatible_data_has_actual_smooth_compatible_approximants
      P hP p hp data h hf hh hFin hRead
  let gN (n : ℕ) (x : S) := hN n (x:X)
  let fN (n : ℕ) (x : X) := f₀ n x + ((∫ y : S, gN n y ∂σ) - ∫ y : X, f₀ n y ∂μ)/(μ univ).toReal
  have hFS (n : ℕ) : ContDiff ℝ ∞ (fN n) := (hAll n).2.2.1
  have hGS (n : ℕ) : ContDiff ℝ ∞ (hN n) := (hAll n).2.2.2.1
  have hFM (n : ℕ) : MemLp (fN n) (ep p) μ := (hAll n).2.2.2.2.1
  have hGF (n : ℕ) : BN p (gN n) < ⊤ := (hAll n).2.2.2.2.2
  have hFR (n : ℕ) : (((WithLp.ofLp (D n).val).1 : F) : X → ℝ) =ᵐ[μ] fN n := (hDataRead n).1
  have hGR (n : ℕ) : (((WithLp.ofLp (D n).val).2 : M) : S → ℝ) =ᵐ[σ] gN n := (hDataRead n).2
  obtain ⟨hfDiff,hfNorm⟩ := body_controls hp hf hFM hTF
  have hgMeas (n : ℕ) : Measurable (gN n) := (hGS n).continuous.measurable.comp measurable_subtype_coe
  obtain ⟨hgDiff,hgC,hgNorm⟩ := boundary_controls hp hh hFin hgMeas hGF hTG
  have hFor (n : ℕ) : ∃ v : X → ℝ, SmoothRead p K (inv (D n)).val.val (fN n) (hN n) v :=
    hSupply (D n) (fN n) (hN n) (hFS n) (hGS n) (hGF n) (hFR n) (hGR n)
  choose v hv using hFor
  have htError : Tendsto (fun q : ℕ × ℕ =>
      K*(N p (fN q.1-fN q.2) + R p (gN q.1-gN q.2))) atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using (hfDiff.add hgC).const_mul K
  obtain ⟨a,hA⟩ := all_jets_converge htError (sum_dist_control hp hSupply hFS hGS hFR hGR hgDiff hv)
  obtain ⟨hJ,hW,hP⟩ := pass_to_weak_hessian hp hv hFR hDataT hA
  exact ⟨a (.inl 0),fun i => a (.inl i.succ),fun i j => a (.inr (i,j)),
    hJ 0,fun i => hJ i.succ,hW,hP,
    bound_of_limit (fun n => (hv n).mem) (fun n => (hv n).bound) hA hfNorm hgNorm⟩

run_cmd recordBoundary "THE_ORIGINAL_GENERAL_WEAK_SOLUTION_HAS_THE_IDENTICAL_SMOOTH_CONSTANT"


set_option linter.unusedTactic false in
theorem the_same_mean_zero_inverse_has_the_general_actual_W2p_and_Besov_estimate :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let S := ↥(Metric.sphere (0 : E4) 1);
  let μ := (volume : Measure E4).restrict B;
  let σ : Measure S := (volume : Measure E4).toSphere;
  let F := Lp ℝ 2 μ;
  let M := Lp ℝ 2 σ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let G := WithLp 2 (F × M);
  let V := (μ Set.univ).toReal;
  let b := S4StereographicMetric.basis;
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let Smooth : Set A := {a | ∃ f : E4 → ℝ, ContDiff ℝ ∞ f ∧
    ((a 0 : F) : E4 → ℝ) =ᵐ[μ] f ∧
    ∀ i : Fin 4, ((a i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i};
  let Weak : Set A := {a | ∀ φ : E4 → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
    ∀ i : Fin 4, (∫ x : E4, (a i.succ : F) x * φ x ∂μ) =
      -(∫ x : E4, (a 0 : F) x * d φ i x ∂μ)};
  let C := Metric.closedBall (0 : E4) 1;
  let dc := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ u C x (b i);
  let lapC := fun (u : E4 → ℝ) (x : E4) =>
    ∑ i : Fin 4, fderivWithin ℝ (dc u i) C x (b i);
  let normalC := fun (u : E4 → ℝ) (θ : S) =>
    fderivWithin ℝ u C (θ : E4) (θ : E4);
  let normal := fun (u : E4 → ℝ) (θ : S) => fderiv ℝ u (θ : E4) (θ : E4);
  let lap := fun (u : E4 → ℝ) (x : E4) => ∑ i : Fin 4, fderiv ℝ (d u i) x (b i);
  0 < V ∧
  ∃ (H : Submodule ℝ A) (avg : H →L[ℝ] ℝ) (constant : ℝ →L[ℝ] H) (trace : H →L[ℝ] M),
    (H : Set A) = Weak ∧ (H : Set A) = closure Smooth ∧ IsClosed (H : Set A) ∧
    (∀ u v : H, (u.val 0 : F) = v.val 0 → u = v) ∧
    (∀ u : H, avg u = (∫ x : E4, (u.val 0 : F) x ∂μ) / V) ∧
    (∀ (t : ℝ), avg (constant t) = t ∧
      (((constant t).val 0 : F) : E4 → ℝ) =ᵐ[μ] (fun _ => t) ∧
      ((trace (constant t) : M) : S → ℝ) =ᵐ[σ] (fun _ => t) ∧
      (∀ i : Fin 4, (constant t).val i.succ = 0)) ∧
    (∀ u : H, ‖trace u‖ ^ 2 ≤ 32 * ‖u‖ ^ 2) ∧
    (∀ u : H, avg u = 0 → ‖u‖ ^ 2 ≤ 65 * ∑ i : Fin 4, ‖u.val i.succ‖ ^ 2) ∧
    (∀ (v : H) (f : E4 → ℝ), ContDiff ℝ ∞ f →
      ((v.val 0 : F) : E4 → ℝ) =ᵐ[μ] f →
      (∀ i : Fin 4, ((v.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i) →
      ((trace v : M) : S → ℝ) =ᵐ[σ] (fun θ : S => f (θ : E4))) ∧
    let test := fun (d : G) (u v : H) =>
      (∑ i : Fin 4, ∫ x : E4, (u.val i.succ : F) x * (v.val i.succ : F) x ∂μ) =
        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ * (trace v : M) θ ∂σ) -
          (∫ x : E4, ((WithLp.ofLp d).1 : F) x * (v.val 0 : F) x ∂μ);
    ∃ P : Submodule ℝ G,
      (P : Set G) = {d | (∫ x : E4, ((WithLp.ofLp d).1 : F) x ∂μ) =
                        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ ∂σ)} ∧
      IsClosed (P : Set G) ∧
      ∃ inverse : P →L[ℝ] LinearMap.ker avg.toLinearMap,
        (∀ d : P,
          let u : H := (inverse d).val;
          avg u = 0 ∧
          ‖u‖ ≤ (65 * (1 + Real.sqrt 32)) * ‖d‖ ∧
          (∀ v : H, test d.val u v) ∧
          (∀ u' : H, avg u' = 0 → (∀ v : H, test d.val u' v) → u' = u)) ∧
        (∀ (u : E4 → ℝ) (a : H), ContDiff ℝ ∞ u → avg a = 0 →
          ((a.val 0 : F) : E4 → ℝ) =ᵐ[μ] u →
          (∀ i : Fin 4, ((a.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d u i) →
          ∃ d₀ : P,
            (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] lap u ∧
            (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ] normal u ∧
            (inverse d₀).val = a) ∧
        ∀ p : ℝ, 2 < p →
          let ep := ENNReal.ofReal p;
          let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4));
          let surf := fun h : E4 → ℝ =>
            (∫⁻ x : S, ENNReal.ofReal (|h (x : E4)| ^ p) ∂σ) +
            ∫⁻ q : S × S, ENNReal.ofReal (|h (q.2 : E4) - h (q.1 : E4)| ^ p /
              (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
          let N := fun f : E4 → ℝ => (eLpNorm f ep μ).toReal;
          let W₂ := fun f : E4 → ℝ => N f + (∑ i : Fin 4, N (dc f i)) +
            ∑ i : Fin 4, ∑ j : Fin 4, N (dc (dc f i) j);
          ∃ Aₚ > (0 : ℝ),
            (∀ (d₀ : P) (fSmooth hSmooth : E4 → ℝ),
              ContDiff ℝ ∞ fSmooth → ContDiff ℝ ∞ hSmooth →
              surf hSmooth < ⊤ →
              (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] fSmooth →
              (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ]
                (fun θ : S => hSmooth (θ : E4)) →
              let u : H := (inverse d₀).val;
              ∃ (uSmooth : E4 → ℝ) (approximants : ℕ → E4 → ℝ),
                ContDiffOn ℝ ∞ uSmooth C ∧
                ((u.val 0 : F) : E4 → ℝ) =ᵐ[μ] uSmooth ∧
                (∀ i : Fin 4, ((u.val i.succ : F) : E4 → ℝ) =ᵐ[μ] dc uSmooth i) ∧
                EqOn (lapC uSmooth) fSmooth C ∧
                (∀ θ : S, normalC uSmooth θ = hSmooth (θ : E4)) ∧
                ((trace u : M) : S → ℝ) =ᵐ[σ] (fun θ : S => uSmooth (θ : E4)) ∧
                (∫ x : E4, uSmooth x ∂μ) = 0 ∧
                (∀ n, ContDiff ℝ ∞ (approximants n) ∧ HasCompactSupport (approximants n)) ∧
                TendstoUniformlyOn approximants uSmooth atTop C ∧
                (∀ i : Fin 4, TendstoUniformlyOn (fun n => d (approximants n) i) (dc uSmooth i) atTop C) ∧
                TendstoUniformlyOn (fun n => lap (approximants n)) (lapC uSmooth) atTop C ∧
                MemLp uSmooth ep μ ∧ (∀ i : Fin 4, MemLp (dc uSmooth i) ep μ) ∧
                (∀ i j : Fin 4, MemLp (dc (dc uSmooth i) j) ep μ) ∧
                W₂ uSmooth ≤ Aₚ * (N fSmooth + (surf hSmooth).toReal ^ (1 / p))) ∧
            let BN := fun h : S → ℝ =>
              (∫⁻ x : S, ENNReal.ofReal (|h x| ^ p) ∂σ) +
              ∫⁻ q : S × S, ENNReal.ofReal (|h q.2 - h q.1| ^ p /
                (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
            let Jp := Lp ℝ ep μ;
            ∀ (data : P) (h : S → ℝ),
              let f : E4 → ℝ := (WithLp.ofLp data.val).1;
              MemLp f ep μ → Measurable h → BN h < ⊤ →
              (((WithLp.ofLp data.val).2 : M) : S → ℝ) =ᵐ[σ] h →
              let u : H := (inverse data).val;
              ∃ (U₀ : Jp) (U₁ : Fin 4 → Jp) (U₂ : Fin 4 → Fin 4 → Jp),
                (fun x : E4 => U₀ x) =ᵐ[μ] ((u.val 0 : F) : E4 → ℝ) ∧
                (∀ i : Fin 4, (fun x : E4 => U₁ i x) =ᵐ[μ] ((u.val i.succ : F) : E4 → ℝ)) ∧
                (∀ i j : Fin 4, ∀ ψ : E4 → ℝ,
                  ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
                  (∫ x : E4, U₂ i j x * ψ x ∂μ) = -(∫ x : E4, U₁ i x * d ψ j x ∂μ)) ∧
                (∀ᵐ x : E4 ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
                N (fun x : E4 => U₀ x) + (∑ i : Fin 4, N (fun x : E4 => U₁ i x)) +
                  (∑ i : Fin 4, ∑ j : Fin 4, N (fun x : E4 => U₂ i j x)) ≤
                    Aₚ * (N f + (BN h).toReal ^ (1 / p)) := by
  intro E4 B S μ σ F M A G V b d Smooth Weak C dc lapC normalC normal lap
  obtain ⟨hVol,H,avg,constant,trace,hWeak,hSmooth,hClosed,hFaithful,hAvg,hConst,hTrace,
    hCoercive,hTraceRead,P,hCompatible,hPClosed,inverse,hWeakSolve,hSmoothSolve,hEstimate⟩ :=
    OriginalUnitBallSmoothNeumannInverseHasActualBesovAPrioriEstimate.the_same_smooth_mean_zero_inverse_has_the_actual_sphere_Besov_estimate
  refine ⟨hVol,H,avg,constant,trace,hWeak,hSmooth,hClosed,hFaithful,hAvg,hConst,hTrace,
    hCoercive,hTraceRead,P,hCompatible,hPClosed,inverse,hWeakSolve,hSmoothSolve,?_⟩
  intro p hp ep dS surf N W₂
  obtain ⟨K,hK,hSmoothBound⟩ := hEstimate p hp
  refine ⟨K,hK,hSmoothBound,?_⟩
  have hSupply : Supply p K inverse := by
    intro data f g hf hg hFin hF hG
    obtain ⟨v,_,hv,hv₀,hv₁,hLap,_,_,_,_,_,_,_,hm₀,hm₁,hm₂,hBd⟩ :=
      hSmoothBound data f g hf hg hFin hF hG
    refine ⟨v,hv,?_ ,hLap,?_,hBd⟩
    · intro k
      exact Fin.cases hv₀ hv₁ k
    · intro k
      cases k with
      | inl k => exact Fin.cases hm₀ hm₁ k
      | inr k => exact hm₂ k.1 k.2
  exact general_result hp hCompatible hSupply


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseHasActualGeneralW2pEstimate
