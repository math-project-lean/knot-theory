import KnotHolonomy.ProofExecution20261113.OriginalUnitBallScalarWeakCoreHasItsCompleteMeanZeroH1
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallActualWeakJetsHaveSmoothCoreDensity
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakCoreHasActualTraceAndGreenIdentity
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallActualMeanZeroNeumannWeakInverse

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallFullWeakDomainHasItsActualNeumannInverse

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B955:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_bb3b8b8d913b_B955_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E := S4StereographicMetric.E4
private abbrev B : Set E := Metric.ball 0 1
private abbrev K : Set E := Metric.closedBall 0 1
private abbrev S := ↥(Metric.sphere (0 : E) 1)
private abbrev μ : Measure E := (volume : Measure E).restrict B
private abbrev σ : Measure S := (volume : Measure E).toSphere
private abbrev b := S4StereographicMetric.basis
private abbrev d (u : E → ℝ) (i : Fin 4) (x : E) := fderiv ℝ u x (b i)
private abbrev normal (u : E → ℝ) (θ : S) := fderiv ℝ u (θ : E) (θ : E)
private abbrev lap (u : E → ℝ) (x : E) := ∑ i : Fin 4, fderiv ℝ (d u i) x (b i)

private theorem normal_memLp {u : E → ℝ} (hu : ContDiff ℝ ∞ u) :
    MemLp (normal u) 2 σ := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have h : Continuous (normal u) :=
    ((hu.continuous_fderiv (by simp)).comp continuous_subtype_val).clm_apply continuous_subtype_val
  exact h.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem lap_memLp {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (hμ : μ Set.univ < ⊤) :
    MemLp (lap u) 2 μ := by
  let _ : IsFiniteMeasure μ := ⟨hμ⟩
  have hd (i : Fin 4) : ContDiff ℝ 1 (d u i) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  have h : Continuous (lap u) := continuous_finsetSum Finset.univ fun i _ =>
    ((hd i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn h.continuousOn
  apply (memLp_const C).mono' h.aestronglyMeasurable
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact hC x (Metric.ball_subset_closedBall hx)

private theorem integral_mul_of_ae_right_one
    {α : Type*} [MeasurableSpace α] {ν : Measure α} (f : α → ℝ)
    {g : α → ℝ} (hg : g =ᵐ[ν] fun _ => 1) :
    (∫ x, f x * g x ∂ν) = ∫ x, f x ∂ν := by
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  rw [hx, mul_one]

run_cmd recordBoundary "ACTUAL_LAPLACIAN_AND_NORMAL_L2"

theorem the_actual_unit_ball_weak_domain_and_its_compatible_data_have_a_neumann_inverse :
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
        ∀ (u : E4 → ℝ) (a : H), ContDiff ℝ ∞ u → avg a = 0 →
          ((a.val 0 : F) : E4 → ℝ) =ᵐ[μ] u →
          (∀ i : Fin 4, ((a.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d u i) →
          ∃ d₀ : P,
            (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] lap u ∧
            (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ] normal u ∧
            (inverse d₀).val = a := by
  intro E4 B S μ σ F M A G V b d Smooth Weak normal lap
  obtain ⟨hV,hμ,H,hH,hClosed,hIn,hFaith,avg,constant,hConst0,hConstGrad,hAvgConst,hAvg⟩ :=
    OriginalUnitBallScalarWeakCoreHasItsCompleteMeanZeroH1.the_original_unit_ball_smooth_core_has_its_complete_mean_zero_H1
  have hDom : (H : Set A) = Weak := by
    refine subset_antisymm hIn ?_
    rw [hH]
    exact OriginalUnitBallActualWeakJetsHaveSmoothCoreDensity.the_same_unit_ball_distributional_H1_jet_is_in_its_smooth_core_closure
  obtain ⟨trace,hTrace,hTraceAE,hGreenAll⟩ :=
    OriginalUnitBallWeakCoreHasActualTraceAndGreenIdentity.the_same_unit_ball_H1_core_has_actual_trace_and_first_green_identity H hH
  have hConstTrace (t : ℝ) : ((trace (constant t) : M) : S → ℝ) =ᵐ[σ] (fun _ => t) := by
    apply hTraceAE (constant t) (fun _ => t) contDiff_const (hConst0 t)
    intro i
    rw [hConstGrad t i]
    have he : d (fun _ : E4 => t) i = 0 := by
      funext x
      change fderiv ℝ (fun _ : E4 => t) x (b i) = 0
      rw [fderiv_fun_const]
      exact zero_apply _
    change ((0 : F) : E4 → ℝ) =ᵐ[μ] d (fun _ : E4 => t) i
    rw [he]
    exact Lp.coeFn_zero ℝ 2 μ
  have hConst (t : ℝ) : avg (constant t) = t ∧
      (((constant t).val 0 : F) : E4 → ℝ) =ᵐ[μ] (fun _ => t) ∧
      ((trace (constant t) : M) : S → ℝ) =ᵐ[σ] (fun _ => t) ∧
      (∀ i : Fin 4, (constant t).val i.succ = 0) :=
    ⟨hAvgConst t,hConst0 t,hConstTrace t,hConstGrad t⟩
  have hAvgRead (a : H) := (hAvg a).1
  have hPoincare (a : H) := (hAvg a).2.2
  obtain ⟨P,hP,hPClosed,inverse,hInverse⟩ :=
    OriginalUnitBallActualMeanZeroNeumannWeakInverse.the_original_compatible_ball_data_have_their_mean_zero_weak_neumann_inverse
      H hClosed avg constant trace hAvgRead hConst hTrace hPoincare
  refine ⟨hV,H,avg,constant,trace,hDom,hH,hClosed,hFaith,hAvgRead,hConst,hTrace,hPoincare,hTraceAE,
    P,hP,hPClosed,inverse,hInverse,?_⟩
  intro u a hu ha ha0 haGrad
  have hu₂ : ContDiffOn ℝ 2 u Set.univ := (hu.of_le (by simp)).contDiffOn
  have hGreen := hGreenAll Set.univ isOpen_univ (subset_univ _) u hu₂
  have hLap : MemLp (lap u) 2 μ := lap_memLp hu hμ
  have hNormal : MemLp (normal u) 2 σ := normal_memLp hu
  let data : G := WithLp.toLp 2 (hLap.toLp (lap u), hNormal.toLp (normal u))
  have hReadLap : (((WithLp.ofLp data).1 : F) : E4 → ℝ) =ᵐ[μ] lap u :=
    hLap.coeFn_toLp
  have hReadNormal : (((WithLp.ofLp data).2 : M) : S → ℝ) =ᵐ[σ] normal u :=
    hNormal.coeFn_toLp
  have hCompatible : (∫ x : E4, lap u x ∂μ) = ∫ θ : S, normal u θ ∂σ := by
    have hOne :
        (∑ i : Fin 4, ∫ x : E4, d u i x * ((constant 1).val i.succ : F) x ∂μ) =
          (∫ θ : S, normal u θ * (trace (constant 1) : M) θ ∂σ) -
            ∫ x : E4, lap u x * ((constant 1).val 0 : F) x ∂μ :=
      (hGreen (constant 1)).2.2.2
    have hGradZero (i : Fin 4) :
        (∫ x : E4, d u i x * ((constant 1).val i.succ : F) x ∂μ) = 0 := by
      rw [hConstGrad 1 i, ← integral_zero E4 ℝ]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      rw [hx]
      exact mul_zero _
    have hSum : (∑ i : Fin 4, ∫ x : E4, d u i x * ((constant 1).val i.succ : F) x ∂μ) = 0 := by
      simp only [hGradZero, Finset.sum_const_zero]
    rw [hSum, integral_mul_of_ae_right_one (normal u) (hConstTrace 1),
      integral_mul_of_ae_right_one (lap u) (hConst0 1)] at hOne
    exact (sub_eq_zero.mp hOne.symm).symm
  have hData : data ∈ P := by
    change data ∈ (P : Set G)
    rw [hP]
    change (∫ x : E4, ((WithLp.ofLp data).1 : F) x ∂μ) =
      ∫ θ : S, ((WithLp.ofLp data).2 : M) θ ∂σ
    rw [integral_congr_ae hReadLap, integral_congr_ae hReadNormal]
    exact hCompatible
  let d₀ : P := ⟨data,hData⟩
  refine ⟨d₀,hReadLap,hReadNormal,?_⟩
  symm
  apply (hInverse d₀).2.2.2 a ha
  intro v
  have hGrad (i : Fin 4) :
      (∫ x : E4, (a.val i.succ : F) x * (v.val i.succ : F) x ∂μ) =
      ∫ x : E4, d u i x * (v.val i.succ : F) x ∂μ := by
    apply integral_congr_ae
    filter_upwards [haGrad i] with x hx
    rw [hx]
  have hBdry :
      (∫ θ : S, ((WithLp.ofLp data).2 : M) θ * (trace v : M) θ ∂σ) =
        ∫ θ : S, normal u θ * (trace v : M) θ ∂σ := by
    apply integral_congr_ae
    filter_upwards [hReadNormal] with θ hθ
    rw [hθ]
  have hInterior :
      (∫ x : E4, ((WithLp.ofLp data).1 : F) x * (v.val 0 : F) x ∂μ) =
        ∫ x : E4, lap u x * (v.val 0 : F) x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hReadLap] with x hx
    rw [hx]
  change (∑ i : Fin 4, ∫ x : E4, (a.val i.succ : F) x * (v.val i.succ : F) x ∂μ) =
      (∫ θ : S, ((WithLp.ofLp data).2 : M) θ * (trace v : M) θ ∂σ) -
        ∫ x : E4, ((WithLp.ofLp data).1 : F) x * (v.val 0 : F) x ∂μ
  simp only [hGrad,hBdry,hInterior]
  exact (hGreen v).2.2.2

run_cmd recordBoundary "ACTUAL_FULL_WEAK_DOMAIN_AND_SMOOTH_RECOVERY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallFullWeakDomainHasItsActualNeumannInverse
