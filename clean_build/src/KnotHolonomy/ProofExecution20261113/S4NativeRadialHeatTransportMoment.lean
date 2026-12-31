import KnotHolonomy.ProofExecution20261113.S4NativeNormalExponentialAndRadialJacobian
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open MeasureTheory Set Filter KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped InnerProductSpace Topology BigOperators ContDiff Pointwise Interval

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4NativeRadialHeatTransportMoment

universe u


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B639:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_413137efb805_B639_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B639" then
    IO.FS.withFile "B639_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev ChartPair := E4 × E4

private abbrev radialPoint (z : ChartPair) (s : ℝ) : ChartPair := (s • z.1, z.2)

private def moment {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (j : ℕ) (F : ChartPair → A) (z : ChartPair) : A :=
  -∫ s in (0 : ℝ)..1, (s ^ (j - 1)) • F (radialPoint z s)

private theorem radialPoint_mem {ρ : ℝ} {Y : Set E4} {z : ChartPair}
    (hz : z ∈ Metric.ball (0 : E4) ρ ×ˢ Y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    radialPoint z s ∈ Metric.ball (0 : E4) ρ ×ˢ Y := by
  have hz₁ : ‖z.1‖ < ρ := by
    simpa only [Metric.mem_ball, dist_zero_right] using hz.1
  refine ⟨?_, hz.2⟩
  change dist (s • z.1) 0 < ρ
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg z.1) hs.2).trans_lt hz₁

private def parameterDerivative {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (G : ChartPair × ℝ → A) (zt : ChartPair × ℝ) : ChartPair →L[ℝ] A :=
  (fderiv ℝ G zt).comp (ContinuousLinearMap.inl ℝ ChartPair ℝ)

private theorem parameterDerivative_smooth {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {U : Set (ChartPair × ℝ)} {G : ChartPair × ℝ → A}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) :
    ContDiffOn ℝ ∞ (parameterDerivative G) U := by
  exact ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hG).2.clm_comp contDiffOn_const

private theorem interval_parameter_fderiv {A : Type u}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    {U : Set (ChartPair × ℝ)} {G : ChartPair × ℝ → A}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) {z : ChartPair}
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, (z, s) ∈ U) :
    HasFDerivAt (fun x => ∫ s in (0 : ℝ)..1, G (x, s))
      (∫ s in (0 : ℝ)..1, parameterDerivative G (z, s)) z := by
  classical
  have hTube : ({z} : Set ChartPair) ×ˢ Icc (0 : ℝ) 1 ⊆ U := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    have hx' : x = z := Set.mem_singleton_iff.mp hx
    subst x
    exact hz s hs
  obtain ⟨S, T, hS, _, hzS, hIT, hST⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hU hTube
  have hzS' : z ∈ S := hzS (Set.mem_singleton z)
  obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hzS')
  let K : Set ChartPair := Metric.closedBall z (δ / 2)
  have hKδ : K ⊆ Metric.ball z δ := Metric.closedBall_subset_ball (by linarith)
  have hKU : K ×ˢ Icc (0 : ℝ) 1 ⊆ U := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact hST ⟨hδS (hKδ hx), hIT ht⟩
  have hK : K ∈ 𝓝 z := Metric.closedBall_mem_nhds _ (by linarith)
  have hGd := parameterDerivative_smooth hU hG
  have hCont (x : ChartPair) (hx : x ∈ K) :
      ContinuousOn (fun t : ℝ => G (x, t)) (Icc 0 1) :=
    hG.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => hKU ⟨hx, ht⟩)
  have hContD : ContinuousOn (fun t : ℝ => parameterDerivative G (z, t)) (Icc 0 1) :=
    hGd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hz
  have hu : Ι (0 : ℝ) 1 ⊆ Icc 0 1 :=
    (uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)) ▸ uIoc_subset_uIcc
  have hStrong : ∀ᶠ x in 𝓝 z,
      AEStronglyMeasurable (fun t : ℝ => G (x, t)) (volume.restrict (Ι (0 : ℝ) 1)) := by
    filter_upwards [hK] with x hx
    exact ((hCont x hx).mono hu).aestronglyMeasurable measurableSet_uIoc
  have hzK : z ∈ K := Metric.mem_closedBall_self (by linarith)
  have hCompact : IsCompact K := isCompact_closedBall z (δ / 2)
  have hBound : BddAbove ((fun p : ChartPair × ℝ => ‖parameterDerivative G p‖) ''
      (K ×ˢ Icc (0 : ℝ) 1)) :=
    (hCompact.prod isCompact_Icc).bddAbove_image (hGd.continuousOn.norm.mono hKU)
  obtain ⟨C, hC⟩ := hBound
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x t => G (x, t)) (F' := fun x t => parameterDerivative G (x, t))
    (μ := volume) (bound := fun _ => C) hK hStrong
    ((hCont z hzK).intervalIntegrable_of_Icc zero_le_one)
    ((hContD.mono hu).aestronglyMeasurable measurableSet_uIoc) ?_
    (intervalIntegrable_const) ?_
  · exact Eventually.of_forall fun t ht x hx =>
      hC (mem_image_of_mem _ (show (x, t) ∈ K ×ˢ Icc (0 : ℝ) 1 from ⟨hx, hu ht⟩))
  · refine Eventually.of_forall fun t ht x hx => ?_
    have hPair : HasFDerivAt (fun q : ChartPair => (q, t))
        (ContinuousLinearMap.inl ℝ ChartPair ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have hAt := hG.differentiableOn (by norm_num) (x, t) (hKU ⟨hx, hu ht⟩)
    exact (hAt.differentiableAt (hU.mem_nhds (hKU ⟨hx, hu ht⟩))).hasFDerivAt.comp x hPair

run_cmd recordBoundary "DOMINATED_JOINT_PARAMETER_DERIVATIVE"

private theorem interval_parameter_smooth (n : ℕ)
    {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    {Ω : Set ChartPair} {U : Set (ChartPair × ℝ)} {G : ChartPair × ℝ → A}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hRect : Ω ×ˢ Icc (0 : ℝ) 1 ⊆ U) :
    ContDiffOn ℝ n (fun z => ∫ s in (0 : ℝ)..1, G (z, s)) Ω := by
  induction n generalizing A with
  | zero =>
    apply contDiffOn_zero.mpr
    intro z hz
    exact (interval_parameter_fderiv hU hG (fun s hs => hRect ⟨hz, hs⟩)).continuousAt.continuousWithinAt
  | succ n ih =>
    have hDeriv (z : ChartPair) (hz : z ∈ Ω) :
        HasFDerivAt (fun x => ∫ s in (0 : ℝ)..1, G (x, s))
          (∫ s in (0 : ℝ)..1, parameterDerivative G (z, s)) z :=
      interval_parameter_fderiv hU hG (fun s hs => hRect ⟨hz, hs⟩)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨fun z hz => (hDeriv z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hSmooth := ih (parameterDerivative_smooth hU hG)
    exact hSmooth.congr fun z hz => (hDeriv z hz).fderiv

private theorem moment_smooth {A : Type u}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    {ρ : ℝ} {Y : Set E4} (hY : IsOpen Y) (j : ℕ) {F : ChartPair → A}
    (hF : ContDiffOn ℝ ∞ F (Metric.ball (0 : E4) ρ ×ˢ Y)) :
    ContDiffOn ℝ ∞ (moment j F) (Metric.ball (0 : E4) ρ ×ˢ Y) := by
  let Ω := Metric.ball (0 : E4) ρ ×ˢ Y
  let scale : ChartPair × ℝ → ChartPair := fun p => radialPoint p.1 p.2
  let U := scale ⁻¹' Ω
  let G : ChartPair × ℝ → A := fun p => p.2 ^ (j - 1) • F (scale p)
  have hΩ : IsOpen Ω := Metric.isOpen_ball.prod hY
  have hScale : ContDiff ℝ ∞ scale := by
    change ContDiff ℝ ∞ (fun p : ChartPair × ℝ => (p.2 • p.1.1, p.1.2))
    fun_prop
  have hU : IsOpen U := hΩ.preimage hScale.continuous
  have hRect : Ω ×ˢ Icc (0 : ℝ) 1 ⊆ U := by
    rintro ⟨z, s⟩ ⟨hz, hs⟩
    exact radialPoint_mem hz hs
  have hG : ContDiffOn ℝ ∞ G U :=
    (contDiff_snd.pow _).contDiffOn.smul
      (hF.comp hScale.contDiffOn (fun _ hp => hp))
  exact ((contDiffOn_infty.mpr fun n => interval_parameter_smooth n hΩ hU hG hRect)).neg

run_cmd recordBoundary "ORIGINAL_MOMENT_JOINT_SMOOTHNESS_IN_BOTH_COORDINATES"

private theorem radialPoint_continuous (z : ChartPair) : Continuous (radialPoint z) := by
  exact (continuous_id.smul continuous_const).prodMk continuous_const

private theorem radialPoint_hasDerivAt (z : ChartPair) (r : ℝ) :
    HasDerivAt (radialPoint z) (z.1, (0 : E4)) r := by
  let l := ContinuousLinearMap.toSpanSingleton ℝ (z.1, (0 : E4))
  have hv : (fun s : ℝ => l s + ((0 : E4), z.2)) = radialPoint z := by
    funext s
    simp [l, radialPoint]
  have hl : HasFDerivAt (radialPoint z) l r := by
    rw [← hv]
    exact l.hasFDerivAt.add_const ((0 : E4), z.2)
  simpa [l] using hl.hasDerivAt

private theorem ray_source_continuousOn {A : Type u}
    [NormedAddCommGroup A] [NormedSpace ℝ A] {Ω : Set ChartPair}
    {F : ChartPair → A} (hF : ContinuousOn F Ω) (j : ℕ) (z : ChartPair) :
    ContinuousOn (fun s : ℝ => s ^ (j - 1) • F (radialPoint z s))
      (radialPoint z ⁻¹' Ω) :=
  (continuous_id.pow _).continuousOn.smul
    (hF.comp (radialPoint_continuous z).continuousOn (fun _ hx => hx))

private theorem scaled_moment_eq {A : Type u}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    {j : ℕ} (hj : 0 < j) (F : ChartPair → A) (z : ChartPair) (r : ℝ) :
    r ^ j • moment j F (radialPoint z r) =
      -(∫ s in (0 : ℝ)..r, s ^ (j - 1) • F (radialPoint z s)) := by
  let G : ℝ → A := fun s => s ^ (j - 1) • F (radialPoint z s)
  have hIntegrand : (fun s => G (r * s)) =
      (fun s : ℝ => r ^ (j - 1) • (s ^ (j - 1) • F (radialPoint (radialPoint z r) s))) := by
    funext s
    change (r * s) ^ (j - 1) • F ((r * s) • z.1, z.2) =
      r ^ (j - 1) • (s ^ (j - 1) • F (s • (r • z.1), z.2))
    rw [mul_pow, mul_smul (r ^ (j - 1)) (s ^ (j - 1)), mul_comm r s, mul_smul]
  have hSub := intervalIntegral.smul_integral_comp_mul_left G (a := (0 : ℝ)) (b := 1) r
  rw [mul_zero, mul_one, hIntegrand, intervalIntegral.integral_smul, smul_smul,
    ← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt hj)] at hSub
  change r ^ j • moment j F (radialPoint z r) = -(∫ s in (0 : ℝ)..r, G s)
  rw [← hSub, moment, smul_neg]

private theorem moment_transport {A : Type u}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    {ρ : ℝ} {Y : Set E4} {j : ℕ} (hj : 0 < j) {F : ChartPair → A}
    (hY : IsOpen Y)
    (hF : ContinuousOn F (Metric.ball (0 : E4) ρ ×ˢ Y))
    (hV : DifferentiableOn ℝ (moment j F) (Metric.ball (0 : E4) ρ ×ˢ Y))
    {z : ChartPair} (hz : z ∈ Metric.ball (0 : E4) ρ ×ˢ Y) :
    fderiv ℝ (moment j F) z (z.1, (0 : E4)) + (j : ℝ) • moment j F z = -F z := by
  let Ω := Metric.ball (0 : E4) ρ ×ˢ Y
  let U := radialPoint z ⁻¹' Ω
  let G : ℝ → A := fun s => s ^ (j - 1) • F (radialPoint z s)
  have hΩ : IsOpen Ω := Metric.isOpen_ball.prod hY
  have hU : IsOpen U := hΩ.preimage (radialPoint_continuous z)
  have hI : Icc (0 : ℝ) 1 ⊆ U := fun _ hs => radialPoint_mem hz hs
  have hOne : (1 : ℝ) ∈ U := hI ⟨zero_le_one, le_rfl⟩
  have hG : ContinuousOn G U := ray_source_continuousOn hF j z
  have hRight : HasDerivAt (fun r => -(∫ s in (0 : ℝ)..r, G s)) (-F z) 1 := by
    have hFTC := intervalIntegral.integral_hasDerivAt_right
      ((hG.mono hI).intervalIntegrable_of_Icc zero_le_one)
      (ContinuousOn.stronglyMeasurableAtFilter hU hG 1 hOne)
      (hG.continuousAt (hU.mem_nhds hOne))
    simpa only [G, radialPoint, one_pow, one_smul, Prod.eta] using hFTC.fun_neg
  have hPow : HasDerivAt (fun r : ℝ => r ^ j) (j : ℝ) 1 := by
    simpa only [one_pow, mul_one] using hasDerivAt_pow j (1 : ℝ)
  have hVAt : DifferentiableAt ℝ (moment j F) z :=
    (hV z hz).differentiableAt (hΩ.mem_nhds hz)
  have hVLine : HasDerivAt (fun r : ℝ => moment j F (radialPoint z r))
      (fderiv ℝ (moment j F) z (z.1, (0 : E4))) 1 :=
    hVAt.hasFDerivAt.comp_hasDerivAt_of_eq 1 (radialPoint_hasDerivAt z 1) (by simp [radialPoint])
  have hLeft : HasDerivAt (fun r : ℝ => r ^ j • moment j F (radialPoint z r))
      (fderiv ℝ (moment j F) z (z.1, (0 : E4)) + (j : ℝ) • moment j F z) 1 := by
    simpa only [one_pow, one_smul, radialPoint, Prod.eta] using hPow.fun_smul hVLine
  have hValues : (fun r : ℝ => r ^ j • moment j F (radialPoint z r)) =
      (fun r => -(∫ s in (0 : ℝ)..r, G s)) :=
    funext (scaled_moment_eq hj F z)
  rw [hValues] at hLeft
  exact hLeft.unique hRight

run_cmd recordBoundary "LITERAL_RADIAL_SUBSTITUTION_AND_EULER_EQUATION"

private theorem equation_determines_ray {A : Type u}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    {ρ : ℝ} {Y : Set E4} {j : ℕ} (hj : 0 < j) {F W : ChartPair → A}
    (hY : IsOpen Y)
    (hF : ContinuousOn F (Metric.ball (0 : E4) ρ ×ˢ Y))
    (hW : DifferentiableOn ℝ W (Metric.ball (0 : E4) ρ ×ˢ Y))
    (hEq : ∀ z ∈ Metric.ball (0 : E4) ρ ×ˢ Y,
      fderiv ℝ W z (z.1, (0 : E4)) + (j : ℝ) • W z = -F z) :
    Set.EqOn W (moment j F) (Metric.ball (0 : E4) ρ ×ˢ Y) := by
  intro z hz
  let Ω := Metric.ball (0 : E4) ρ ×ˢ Y
  let G : ℝ → A := fun s => s ^ (j - 1) • F (radialPoint z s)
  let L : ℝ → A := fun s => s ^ j • W (radialPoint z s)
  have hΩ : IsOpen Ω := Metric.isOpen_ball.prod hY
  have hI : MapsTo (radialPoint z) (Icc (0 : ℝ) 1) Ω :=
    fun _ hs => radialPoint_mem hz hs
  have hCont : ContinuousOn L (Icc (0 : ℝ) 1) :=
    (continuous_id.pow _).continuousOn.smul
      (hW.continuousOn.comp (radialPoint_continuous z).continuousOn hI)
  have hDeriv (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : HasDerivAt L (-G r) r := by
    have hzR : radialPoint z r ∈ Ω := hI ⟨hr.1.le, hr.2.le⟩
    let D := fderiv ℝ W (radialPoint z r)
    have hWAt : DifferentiableAt ℝ W (radialPoint z r) :=
      (hW _ hzR).differentiableAt (hΩ.mem_nhds hzR)
    have hWLine : HasDerivAt (fun s => W (radialPoint z s)) (D (z.1, (0 : E4))) r :=
      hWAt.hasFDerivAt.comp_hasDerivAt r (radialPoint_hasDerivAt z r)
    have hPow : HasDerivAt (fun s : ℝ => s ^ j) ((j : ℝ) * r ^ (j - 1)) r := by
      exact hasDerivAt_pow j r
    have hCalc : r ^ j • D (z.1, (0 : E4)) +
        ((j : ℝ) * r ^ (j - 1)) • W (radialPoint z r) = -G r := by
      have hLinearity : D ((radialPoint z r).1, (0 : E4)) = r • D (z.1, (0 : E4)) := by
        rw [← map_smul]
        simp
      have hSame : D ((radialPoint z r).1, (0 : E4)) +
          (j : ℝ) • W (radialPoint z r) = -F (radialPoint z r) := hEq _ hzR
      change _ = -(r ^ (j - 1) • F (radialPoint z r))
      rw [← smul_neg, ← hSame, smul_add, hLinearity, smul_smul, smul_smul]
      rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hj),
        mul_comm (r ^ (j - 1)) (j : ℝ)]
    rw [← hCalc]
    exact hPow.smul hWLine
  have hG : ContinuousOn G (Icc (0 : ℝ) 1) :=
    (ray_source_continuousOn hF j z).mono hI
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    zero_le_one hCont hDeriv (hG.neg.intervalIntegrable_of_Icc zero_le_one)
  have hZero : L (0 : ℝ) = 0 := by simp [L, zero_pow (Nat.ne_of_gt hj)]
  have hOne : L (1 : ℝ) = W z := by simp [L, radialPoint]
  rw [hZero, hOne, sub_zero, intervalIntegral.integral_neg] at hFTC
  exact hFTC.symm

run_cmd recordBoundary "SAME_RAY_UNIQUENESS_AND_DIAGONAL"

theorem original_radial_heat_transport_moment_is_smooth_and_unique :
    ∀ (A : Type u) [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A],
    ∀ (ρ : ℝ), 0 < ρ →
    ∀ (Y : Set E4), IsOpen Y →
    let B := Metric.ball (0 : E4) ρ
    let Ω := B ×ˢ Y
    ∀ (j : ℕ), 0 < j →
    ∀ (F : E4 × E4 → A), ContDiffOn ℝ ∞ F Ω →
    let V := fun z : E4 × E4 =>
      -∫ s in (0 : ℝ)..1, (s ^ (j - 1)) • F (s • z.1, z.2)
    ContDiffOn ℝ ∞ V Ω ∧
    (∀ z ∈ Ω,
      fderiv ℝ V z (z.1, (0 : E4)) + (j : ℝ) • V z = -F z) ∧
    (∀ y ∈ Y, V (0, y) = -((j : ℝ)⁻¹ • F (0, y))) ∧
    ∀ (W : E4 × E4 → A), DifferentiableOn ℝ W Ω →
      (∀ z ∈ Ω,
        fderiv ℝ W z (z.1, (0 : E4)) + (j : ℝ) • W z = -F z) →
      Set.EqOn W V Ω := by
  intro A _ _ _ ρ hρ Y hY B Ω j hj F hF V
  have hSmooth : ContDiffOn ℝ ∞ V Ω := moment_smooth hY j hF
  have hEuler (z : ChartPair) (hz : z ∈ Ω) :
      fderiv ℝ V z (z.1, (0 : E4)) + (j : ℝ) • V z = -F z :=
    moment_transport hj hY hF.continuousOn (hSmooth.differentiableOn (by norm_num)) hz
  refine ⟨hSmooth, hEuler, ?_, ?_⟩
  · intro y hy
    have hz : ((0 : E4), y) ∈ Ω := ⟨Metric.mem_ball_self hρ, hy⟩
    have hAt : (j : ℝ) • V (0, y) = -F (0, y) := by
      have h := hEuler (0, y) hz
      change fderiv ℝ V (0, y) (0 : ChartPair) + (j : ℝ) • V (0, y) = -F (0, y) at h
      simpa only [map_zero, zero_add] using h
    have hjR : (j : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hj
    calc
      V (0, y) = (j : ℝ)⁻¹ • ((j : ℝ) • V (0, y)) := (inv_smul_smul₀ hjR _).symm
      _ = -((j : ℝ)⁻¹ • F (0, y)) := by rw [hAt, smul_neg]
  · intro W hW hEq
    exact equation_determines_ray hj hY hF.continuousOn hW hEq

run_cmd recordBoundary "ORIGINAL_WHOLE_TRANSPORT_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeRadialHeatTransportMoment
