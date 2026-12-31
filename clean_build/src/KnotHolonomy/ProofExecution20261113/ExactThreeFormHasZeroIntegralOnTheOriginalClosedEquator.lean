import KnotHolonomy.ProofExecution20261113.OriginalFourBallBoundaryFlux
import KnotHolonomy.ProofExecution20261113.OriginalChernSimonsGaugeTransitionTransgression

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped BigOperators ContDiff InnerProductSpace _root_.Topology Interval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.ExactThreeFormHasZeroIntegralOnTheOriginalClosedEquator

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B794:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6866b8cb4183_B794_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev E := S4StereographicMetric.E4
private abbrev Equator := Metric.sphere (0 : E) 1
private abbrev S := ↥Equator
private abbrev σ : Measure S := (volume : Measure E).toSphere
private abbrev b := S4StereographicMetric.basis
private abbrev Coefficients := Fin 4 → Fin 4 → E → ℂ

private theorem unit_norm (u : S) : ‖(u : E)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.property

private def closedBand (δ : ℝ) : Set E := {x | |‖x‖ ^ 2 - 1| ≤ δ}

private theorem closedBand_closed (δ : ℝ) : IsClosed (closedBand δ) :=
  isClosed_le (show Continuous (fun x : E => |‖x‖ ^ 2 - 1|) by fun_prop) continuous_const

private theorem exists_band_in_open {O : Set E} (hO : IsOpen O) (hS : Equator ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ closedBand δ ⊆ O := by
  obtain ⟨δ₀, hδ₀, hThick⟩ := (isCompact_sphere (0 : E) 1).exists_cthickening_subset_open hO hS
  let δ := min δ₀ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδSmall : δ ≤ (1 / 2 : ℝ) := min_le_right _ _
  have hδThick : δ ≤ δ₀ := min_le_left _ _
  refine ⟨δ, hδ, fun x hx => hThick ?_⟩
  change |‖x‖ ^ 2 - 1| ≤ δ at hx
  have hne : x ≠ 0 := by
    intro h
    subst x
    norm_num at hx
    linarith
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hne
  let u : E := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    change ‖‖x‖⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hRec : ‖x‖ • u = x := by
    change ‖x‖ • (‖x‖⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hDiff : x - u = (‖x‖ - 1) • u := by rw [sub_smul, one_smul, hRec]
  have hBand : |‖x‖ - 1| ≤ |‖x‖ ^ 2 - 1| := by
    rw [show ‖x‖ ^ 2 - 1 = (‖x‖ - 1) * (‖x‖ + 1) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖x‖ + 1)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [norm_nonneg x])
  apply Metric.mem_cthickening_of_dist_le x u δ₀ Equator (mem_sphere_zero_iff_norm.mpr hu)
  rw [dist_eq_norm, hDiff, norm_smul, Real.norm_eq_abs, hu, mul_one]
  exact hBand.trans (hx.trans hδThick)

private def cutoffArg (δ : ℝ) (x : E) : ℝ := 2 - ((‖x‖ ^ 2 - 1) / (δ / 2)) ^ 2

private def cutoff (δ : ℝ) (x : E) : ℝ := Real.smoothTransition (cutoffArg δ x)

private theorem cutoffArg_smooth (δ : ℝ) : ContDiff ℝ ∞ (cutoffArg δ) := by
  have hn : ContDiff ℝ ∞ (fun x : E => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  unfold cutoffArg
  fun_prop

private theorem cutoff_one_near_sphere (δ : ℝ) (u : S) :
    cutoff δ =ᶠ[𝓝 (u : E)] fun _ => 1 := by
  have hArg : cutoffArg δ (u : E) = 2 := by simp [cutoffArg, unit_norm u]
  have hNear : ∀ᶠ x in 𝓝 (u : E), 1 < cutoffArg δ x :=
    continuousAt_const.eventually_lt (cutoffArg_smooth δ).continuous.continuousAt (by rw [hArg]; norm_num)
  exact hNear.mono fun x hx => Real.smoothTransition.one_of_one_le hx.le

private theorem cutoff_zero_of_not_mem_band {δ : ℝ} (hδ : 0 < δ) {x : E}
    (hx : x ∉ closedBand δ) : cutoff δ x = 0 := by
  have hOut : δ < |‖x‖ ^ 2 - 1| := lt_of_not_ge hx
  have hHalf : 0 < δ / 2 := by positivity
  have hAbs : 2 < |(‖x‖ ^ 2 - 1) / (δ / 2)| := by
    rw [abs_div, abs_of_pos hHalf, lt_div_iff₀ hHalf]
    linarith
  have hSq : (2 : ℝ) ≤ ((‖x‖ ^ 2 - 1) / (δ / 2)) ^ 2 := by
    calc
      _ ≤ (2 : ℝ)^2 := by norm_num
      _ ≤ (|(‖x‖ ^ 2 - 1) / (δ / 2)|)^2 :=
        pow_le_pow_left₀ (by norm_num) hAbs.le 2
      _ = _ := sq_abs _
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hSq)

private theorem extend_from_equator {O : Set E} {T : Coefficients}
    (hO : IsOpen O) (hS : Equator ⊆ O)
    (hT : ∀ i j, ContDiffOn ℝ ∞ (T i j) O) :
    ∃ W : Coefficients, (∀ i j, ContDiff ℝ ∞ (W i j)) ∧
      ∀ i j (u : S), W i j =ᶠ[𝓝 (u : E)] T i j := by
  obtain ⟨δ, hδ, hBand⟩ := exists_band_in_open hO hS
  let W : Coefficients := fun i j x => cutoff δ x • T i j x
  refine ⟨W, ?_, ?_⟩
  · intro i j
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ O
    · have hCut : ContDiff ℝ ∞ (cutoff δ) :=
        Real.smoothTransition.contDiff.comp (cutoffArg_smooth δ)
      exact hCut.contDiffAt.smul ((hT i j x hx).contDiffAt (hO.mem_nhds hx))
    · have hOutside : ∀ᶠ y in 𝓝 x, y ∉ closedBand δ :=
        (closedBand_closed δ).isOpen_compl.mem_nhds (fun hy => hx (hBand hy))
      have hZero : W i j =ᶠ[𝓝 x] fun _ => 0 :=
        hOutside.mono fun y hy => by
          change cutoff δ y • T i j y = 0
          rw [cutoff_zero_of_not_mem_band hδ hy, zero_smul]
      exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (0 : ℂ)) x).congr_of_eventuallyEq hZero
  · intro i j u
    exact (cutoff_one_near_sphere δ u).mono fun x hx => by
      change cutoff δ x • T i j x = T i j x
      rw [hx, one_smul]

run_cmd recordBoundary "ACTUAL_EQUATOR_GERM_EXTENSION_CHECKED"
private def directional (i : Fin 4) (f : E → ℂ) (x : E) : ℂ :=
  fderiv ℝ f x (b i)

private def exterior (T : Coefficients) (i j k : Fin 4) (x : E) : ℂ :=
  directional i (T j k) x - directional j (T i k) x + directional k (T i j) x

private def signedComponents (T : Coefficients) (x : E) : Fin 4 → ℂ :=
  ![exterior T 1 2 3 x, -exterior T 0 2 3 x, exterior T 0 1 3 x, -exterior T 0 1 2 x]

private theorem smooth_directional {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (directional i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem smooth_exterior {T : Coefficients} (hT : ∀ i j, ContDiff ℝ ∞ (T i j))
    (i j k : Fin 4) : ContDiff ℝ ∞ (exterior T i j k) :=
  ((smooth_directional (hT j k) i).sub (smooth_directional (hT i k) j)).add
    (smooth_directional (hT i j) k)

private theorem smooth_signed_component {T : Coefficients}
    (hT : ∀ i j, ContDiff ℝ ∞ (T i j)) (i : Fin 4) :
    ContDiff ℝ ∞ (fun x => signedComponents T x i) := by
  fin_cases i
  · exact smooth_exterior hT 1 2 3
  · exact (smooth_exterior hT 0 2 3).neg
  · exact smooth_exterior hT 0 1 3
  · exact (smooth_exterior hT 0 1 2).neg

private theorem mixed_directional_commute {f : E → ℂ} (hf : ContDiff ℝ ∞ f)
    (i j : Fin 4) (x : E) :
    directional i (directional j f) x = directional j (directional i f) x := by
  have hDiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
  have hEval (v : E) :
      fderiv ℝ (fun t => fderiv ℝ f t v) x =
        (ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x hDiff.hasFDerivAt).fderiv
  change fderiv ℝ (fun t => fderiv ℝ f t (b j)) x (b i) =
    fderiv ℝ (fun t => fderiv ℝ f t (b i)) x (b j)
  rw [hEval (b j), hEval (b i)]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) (b i) (b j)

private theorem directional_exterior {T : Coefficients}
    (hT : ∀ i j, ContDiff ℝ ∞ (T i j)) (i j k l : Fin 4) (x : E) :
    directional l (exterior T i j k) x =
      directional l (directional i (T j k)) x - directional l (directional j (T i k)) x +
        directional l (directional k (T i j)) x := by
  have ha := (smooth_directional (hT j k) i).differentiable (by simp) x
  have hb := (smooth_directional (hT i k) j).differentiable (by simp) x
  have hc := (smooth_directional (hT i j) k).differentiable (by simp) x
  exact congrArg (fun D : E →L[ℝ] ℂ => D (b l))
    ((ha.hasFDerivAt.sub hb.hasFDerivAt).add hc.hasFDerivAt).fderiv

private theorem directional_neg (i : Fin 4) (f : E → ℂ) (x : E) :
    directional i (fun y => -f y) x = -directional i f x := by
  unfold directional
  rw [fderiv_fun_neg]
  rfl

private theorem signed_trace_zero {T : Coefficients}
    (hT : ∀ i j, ContDiff ℝ ∞ (T i j)) (x : E) :
    (∑ i : Fin 4, directional i (fun y => signedComponents T y i) x) = 0 := by
  rw [Fin.sum_univ_four]
  change directional 0 (exterior T 1 2 3) x +
    directional 1 (fun y => -exterior T 0 2 3 y) x +
    directional 2 (exterior T 0 1 3) x +
    directional 3 (fun y => -exterior T 0 1 2 y) x = 0
  simp only [directional_neg, directional_exterior hT]
  rw [mixed_directional_commute (hT 2 3) 0 1 x, mixed_directional_commute (hT 1 3) 0 2 x,
    mixed_directional_commute (hT 1 2) 0 3 x, mixed_directional_commute (hT 0 3) 1 2 x,
    mixed_directional_commute (hT 0 2) 1 3 x, mixed_directional_commute (hT 0 1) 2 3 x]
  ring

run_cmd recordBoundary "EXACT_SECOND_DERIVATIVES_CANCEL"

private def fluxVector (L : ℂ →L[ℝ] ℝ) (T : Coefficients) (x : E) : E :=
  WithLp.toLp 2 (fun i => L (signedComponents T x i))

private def fluxRead (T : Coefficients) (u : S) : ℂ :=
  ∑ i : Fin 4, ((u : E) i : ℂ) * signedComponents T (u : E) i

private theorem flux_vector_smooth (L : ℂ →L[ℝ] ℝ) {T : Coefficients}
    (hT : ∀ i j, ContDiff ℝ ∞ (T i j)) : ContDiff ℝ ∞ (fluxVector L T) := by
  apply contDiff_piLp' 2
  intro i
  exact L.contDiff.comp (smooth_signed_component hT i)

private theorem inner_basis_read (v : E) (i : Fin 4) : inner ℝ v (b i) = v i := by
  simp [S4StereographicMetric.basis, EuclideanSpace.inner_single_right]

private theorem vector_divergence_zero (L : ℂ →L[ℝ] ℝ) {T : Coefficients}
    (hT : ∀ i j, ContDiff ℝ ∞ (T i j)) (x : E) :
    (∑ i : Fin 4, inner ℝ (fderiv ℝ (fluxVector L T) x (b i)) (b i)) = 0 := by
  have hVec : DifferentiableAt ℝ (fluxVector L T) x :=
    (flux_vector_smooth L hT).differentiable (by simp) x
  calc
    _ = ∑ i : Fin 4, L (directional i (fun y => signedComponents T y i) x) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [inner_basis_read]
      let P : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) i
      have hS : DifferentiableAt ℝ (fun y => signedComponents T y i) x :=
        (smooth_signed_component hT i).differentiable (by simp) x
      have hP : fderiv ℝ (fun y => P (fluxVector L T y)) x =
          P.comp (fderiv ℝ (fluxVector L T) x) :=
        (P.hasFDerivAt.comp x hVec.hasFDerivAt).fderiv
      have hL : fderiv ℝ (fun y => L (signedComponents T y i)) x =
          L.comp (fderiv ℝ (fun y => signedComponents T y i) x) :=
        (L.hasFDerivAt.comp x hS.hasFDerivAt).fderiv
      change (P.comp (fderiv ℝ (fluxVector L T) x)) (b i) =
        (L.comp (fderiv ℝ (fun y => signedComponents T y i) x)) (b i)
      rw [← hP, ← hL]
      rfl
    _ = L (∑ i : Fin 4, directional i (fun y => signedComponents T y i) x) :=
      (map_sum L _ _).symm
    _ = 0 := by rw [signed_trace_zero hT x, map_zero]

private theorem outward_read (L : ℂ →L[ℝ] ℝ) (T : Coefficients) (u : S) :
    inner ℝ (fluxVector L T (u : E)) (u : E) = L (fluxRead T u) := by
  have hMul (r : ℝ) (z : ℂ) : L ((r : ℂ) * z) = r * L z := by
    change L (algebraMap ℝ ℂ r * z) = _
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [real_inner_comm, PiLp.inner_apply, fluxRead, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.inner_apply, hMul]
  rfl

private theorem flux_integrable {T : Coefficients}
    (hT : ∀ i j, ContDiff ℝ ∞ (T i j)) : Integrable (fluxRead T) σ := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hCont : Continuous (fluxRead T) := by
    unfold fluxRead
    apply continuous_finsetSum
    intro i _
    let P : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) i
    have hCoord : Continuous (fun u : S => ((P (u : E)) : ℂ)) :=
      Complex.continuous_ofReal.comp (P.continuous.comp continuous_subtype_val)
    exact hCoord.mul ((smooth_signed_component hT i).continuous.comp continuous_subtype_val)
  exact hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem flux_integral_zero {T : Coefficients}
    (hT : ∀ i j, ContDiff ℝ ∞ (T i j)) : (∫ u : S, fluxRead T u ∂σ) = 0 := by
  have hInt := flux_integrable hT
  have hRead (L : ℂ →L[ℝ] ℝ) : L (∫ u : S, fluxRead T u ∂σ) = 0 := by
    have hC : ContDiff ℝ 1 (fluxVector L T) := (flux_vector_smooth L hT).of_le (by simp)
    obtain ⟨_, _, hB788⟩ :=
      OriginalFourBallBoundaryFlux.the_original_four_ball_divergence_is_its_positive_boundary_flux.2
        univ (fluxVector L T) isOpen_univ (subset_univ _) hC.contDiffOn
    have hZero :
        (∫ x in Metric.closedBall (0 : E) 1,
          (∑ i : Fin 4, inner ℝ (fderiv ℝ (fluxVector L T) x (b i)) (b i))) = 0 := by
      simp_rw [vector_divergence_zero L hT]
      exact integral_zero _ _
    rw [← L.integral_comp_comm hInt]
    simp_rw [← outward_read L T]
    exact hB788.symm.trans hZero
  apply Complex.ext
  · simpa using hRead Complex.reCLM
  · simpa using hRead Complex.imCLM

run_cmd recordBoundary "ACTUAL_B788_POSITIVE_FLUX_APPLICATION_CHECKED"

private theorem flux_original_formula (T : Coefficients) (u : S) :
    fluxRead T u =
      ((u : E) 0 : ℂ) * exterior T 1 2 3 u - ((u : E) 1 : ℂ) * exterior T 0 2 3 u +
        ((u : E) 2 : ℂ) * exterior T 0 1 3 u - ((u : E) 3 : ℂ) * exterior T 0 1 2 u := by
  rw [fluxRead, Fin.sum_univ_four]
  change ((u : E) 0 : ℂ) * exterior T 1 2 3 u + ((u : E) 1 : ℂ) * (-exterior T 0 2 3 u) +
    ((u : E) 2 : ℂ) * exterior T 0 1 3 u + ((u : E) 3 : ℂ) * (-exterior T 0 1 2 u) = _
  ring

private theorem exterior_germ_agreement {W T : Coefficients}
    (hGerm : ∀ i j (u : S), W i j =ᶠ[𝓝 (u : E)] T i j)
    (i j k : Fin 4) (u : S) : exterior W i j k u = exterior T i j k u := by
  simp only [exterior, directional, (hGerm j k u).fderiv_eq, (hGerm i k u).fderiv_eq,
    (hGerm i j u).fderiv_eq]


run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_exact_three_form_integrates_to_zero_on_the_original_closed_equator :
let E4 := S4StereographicMetric.E4;
let eq := Metric.sphere (0 : E4) 1;
let S := ↥eq;
let σ := (volume : Measure E4).toSphere;
let b := S4StereographicMetric.basis;
∀ (O : Set E4) (T : Fin 4 → Fin 4 → E4 → ℂ),
  IsOpen O → eq ⊆ O →
  (∀ i j : Fin 4, ContDiffOn ℝ ∞ (T i j) O) →
  let dc := fun (i : Fin 4) (f : E4 → ℂ) (x : E4) => fderiv ℝ f x (b i);
  let dT := fun (i j k : Fin 4) (x : E4) =>
    dc i (T j k) x - dc j (T i k) x + dc k (T i j) x;
  let flux := fun u : S =>
    ((u : E4) 0 : ℂ) * dT 1 2 3 u - ((u : E4) 1 : ℂ) * dT 0 2 3 u +
      ((u : E4) 2 : ℂ) * dT 0 1 3 u - ((u : E4) 3 : ℂ) * dT 0 1 2 u;
  Integrable flux σ ∧ (∫ u : S, flux u ∂σ) = 0
:= by
  run_tac do liftM (recordBoundary "EXACT_PUBLIC_PROOF_ENTER")
  intro E4 eq S area basis O T hO hEq hT dc dT flux
  obtain ⟨W, hW, hGerm⟩ := extend_from_equator hO hEq hT
  have hRead : fluxRead W = flux := by
    funext u
    rw [flux_original_formula, exterior_germ_agreement hGerm 1 2 3 u,
      exterior_germ_agreement hGerm 0 2 3 u, exterior_germ_agreement hGerm 0 1 3 u,
      exterior_germ_agreement hGerm 0 1 2 u]
    rfl
  rw [← hRead]
  exact ⟨flux_integrable hW, flux_integral_zero hW⟩


run_cmd recordBoundary "ORIGINAL_EXACT_FORM_ZERO_FLUX_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.ExactThreeFormHasZeroIntegralOnTheOriginalClosedEquator
