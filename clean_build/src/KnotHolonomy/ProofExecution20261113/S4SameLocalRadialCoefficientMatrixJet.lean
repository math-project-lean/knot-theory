import KnotHolonomy.ProofExecution20261113.S4LiteralRadialCoefficientReduction
import KnotHolonomy.ProofExecution20261113.S4IdentityFilteredHeatCoefficient
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section
open Set Function Filter KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Module
open scoped BigOperators Pointwise ContDiff InnerProductSpace _root_.Topology Interval Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4SameLocalRadialCoefficientMatrixJet


private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B717:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_3de36a0a9aed_B717_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

set_option backward.isDefEq.respectTransparency false

private abbrev Joint := E4 × E4
private abbrev Fiber8 := EuclideanSpace ℂ (Fin 8)
private abbrev Operator := Fiber8 →L[ℂ] Fiber8
private abbrev Index := (Fin 2 ⊕ Fin 2) × Fin 2
private abbrev Mat := Matrix Index Index ℂ
private abbrev axis (i : Fin 4) : Joint := (S4StereographicMetric.basis i, 0)
private abbrev slot {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : Fin 4) (f : Joint → V) (z : Joint) : V := fderiv ℝ f z (axis i)
private abbrev ray (i : Fin 4) (t : ℝ) : E4 := EuclideanSpace.single i t

private def matrixRead (b : Basis Index ℂ Fiber8) : Operator →L[ℝ] Mat :=
  let T : Operator →ₗ[ℂ] Mat :=
    (LinearMap.toMatrixAlgEquiv b).toLinearMap.comp (ContinuousLinearMap.coeLM ℂ)
  (T.restrictScalars ℝ).toContinuousLinearMap

private theorem matrixRead_one (b : Basis Index ℂ Fiber8) :
    matrixRead b (1 : Operator) = 1 :=
  map_one (LinearMap.toMatrixAlgEquiv b)

private theorem matrixRead_mul (b : Basis Index ℂ Fiber8) (T U : Operator) :
    matrixRead b (T * U) = matrixRead b T * matrixRead b U :=
  map_mul (LinearMap.toMatrixAlgEquiv b) T.toLinearMap U.toLinearMap

private theorem smooth_slot {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {O : Set Joint} {f : Joint → V} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (i : Fin 4) :
    ContDiffOn ℝ ∞ (slot i f) O :=
  (hf.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const

private theorem smooth_cut_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B Y : Set E4} (hB : IsOpen B) {y : E4} (hy : y ∈ Y)
    (χ : ContDiffBump (0 : E4)) (hSupp : tsupport (χ : E4 → ℝ) ⊆ B)
    {f : Joint → V} (hf : ContDiffOn ℝ ∞ f (B ×ˢ Y)) :
    ContDiff ℝ ∞ (fun x : E4 => χ x • f (x, y)) := by
  have hSlice : ContDiffOn ℝ ∞ (fun x : E4 => f (x, y)) B :=
    hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx => ⟨hx, hy⟩)
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ B
  · exact χ.contDiffAt.smul (hSlice.contDiffAt (hB.mem_nhds hx))
  · apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
    have hClosed : IsClosed (tsupport (χ : E4 → ℝ)) := isClosed_closure
    filter_upwards [hClosed.isOpen_compl.mem_nhds
      (show x ∉ tsupport (χ : E4 → ℝ) from fun hx' => hx (hSupp hx'))] with t ht
    have ht0 : χ t = 0 := image_eq_zero_of_notMem_tsupport ht
    simp [ht0]

private theorem ray_zero (i : Fin 4) : ray i 0 = (0 : E4) := by
  ext j
  simp [ray]

private theorem ray_line_derivative (i : Fin 4) (y : E4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (ray i s, y)) (axis i) t := by
  let L : ℝ →L[ℝ] Joint := ContinuousLinearMap.toSpanSingleton ℝ (axis i)
  have hEq : (fun s : ℝ => (ray i s, y)) = fun s : ℝ => L s + (0, y) := by
    funext s
    apply Prod.ext
    · change ray i s = s • S4StereographicMetric.basis i + 0
      ext j
      simp [ray, S4StereographicMetric.basis]
    · change y = s • (0 : E4) + y
      simp
  rw [hEq]
  simpa [L] using (L.hasDerivAt (x := t)).add_const ((0, y) : Joint)

private theorem derivatives_of_read_ray {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {O : Set Joint} (hO : IsOpen O) {y : E4} (hy : (0, y) ∈ O)
    (C : V →L[ℝ] W) (f : Joint → V) (hf : ContDiffOn ℝ ∞ f O) (i : Fin 4) :
    deriv (fun t : ℝ => C (f (ray i t, y))) 0 = C (slot i f (0, y)) ∧
    deriv (deriv (fun t : ℝ => C (f (ray i t, y)))) 0 = C (slot i (slot i f) (0, y)) := by
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, (ray i t, y) ∈ O := by
    have hAt : (ray i 0, y) ∈ O := by rwa [ray_zero]
    exact (ray_line_derivative i y 0).continuousAt.tendsto.eventually (hO.mem_nhds hAt)
  have step (g : Joint → V) (hg : ContDiffOn ℝ ∞ g O) (t : ℝ) (ht : (ray i t, y) ∈ O) :
      deriv (fun s : ℝ => C (g (ray i s, y))) t = C (slot i g (ray i t, y)) := by
    have hF : DifferentiableAt ℝ g (ray i t, y) :=
      (hg.contDiffAt (hO.mem_nhds ht)).differentiableAt (by simp)
    have hDeriv : HasDerivAt (fun s : ℝ => g (ray i s, y)) (slot i g (ray i t, y)) t :=
      HasFDerivAt.comp_hasDerivAt t hF.hasFDerivAt (ray_line_derivative i y t)
    exact (HasFDerivAt.comp_hasDerivAt t C.hasFDerivAt hDeriv).deriv
  have hD : deriv (fun t : ℝ => C (f (ray i t, y))) =ᶠ[𝓝 0]
      (fun t : ℝ => C (slot i f (ray i t, y))) :=
    hNear.mono (fun t ht => step f hf t ht)
  refine ⟨by simpa only [ray_zero] using hD.self_of_nhds, ?_⟩
  have hAt : (ray i 0, y) ∈ O := by rwa [ray_zero]
  have hDD := step (slot i f) (smooth_slot hO hf i) 0 hAt
  rw [hD.deriv_eq, hDD, ray_zero]

private theorem derivatives_of_same_ray {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {O : Set Joint} (hO : IsOpen O) {y : E4} (hy : (0, y) ∈ O)
    (C : V →L[ℝ] W) (f : Joint → V) (hf : ContDiffOn ℝ ∞ f O) (g : E4 → W)
    (hGerm : g =ᶠ[𝓝 0] (fun x : E4 => C (f (x, y)))) (i : Fin 4) :
    deriv (fun t : ℝ => g (ray i t)) 0 = C (slot i f (0, y)) ∧
    deriv (deriv (fun t : ℝ => g (ray i t))) 0 = C (slot i (slot i f) (0, y)) := by
  have hRay : Tendsto (ray i) (𝓝 (0 : ℝ)) (𝓝 (0 : E4)) := by
    have h := ((ray_line_derivative i y 0).continuousAt.fst).tendsto
    simpa only [ray_zero] using h
  have h := hGerm.comp_tendsto hRay
  obtain ⟨d, dd⟩ := derivatives_of_read_ray hO hy C f hf i
  exact ⟨h.deriv_eq.trans d, h.deriv.deriv_eq.trans dd⟩

run_cmd recordBoundary "MATRIX_READ_AND_EXACT_FIRST_AND_SECOND_RADIAL_DERIVATIVES"

private abbrev quadratic {X V : Type*} [Ring V] [Module ℝ V]
    (g : Fin 4 → Fin 4 → X → ℝ) (A : Fin 4 → X → V) (x : X) : V :=
  ∑ i : Fin 4, ∑ j : Fin 4, g i j x • (A i x * A j x)

private abbrev sourceTerm {X V : Type*} [Ring V] [Module ℝ V]
    (q : X → ℝ) (L Q V₀ : X → V) (x : X) : V :=
  q x • (1 : V) + L x + Q x - V₀ x

private abbrev rayLap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : E4 → V) : V :=
  ∑ i : Fin 4, deriv (deriv (fun t : ℝ => f (ray i t))) 0

private abbrev jointLap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Joint → V) (z : Joint) : V :=
  ∑ i : Fin 4, slot i (slot i f) z

private theorem same_rayLap {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {O : Set Joint} (hO : IsOpen O) {y : E4} (hy : (0, y) ∈ O)
    (C : V →L[ℝ] W) (f : Joint → V) (hf : ContDiffOn ℝ ∞ f O) (g : E4 → W)
    (hGerm : g =ᶠ[𝓝 0] (fun x : E4 => C (f (x, y)))) :
    rayLap g = C (jointLap f (0, y)) := by
  rw [show jointLap f (0, y) = ∑ i : Fin 4, slot i (slot i f) (0, y) from rfl, map_sum]
  exact Finset.sum_congr rfl (fun i _ => (derivatives_of_same_ray hO hy C f hf g hGerm i).2)

private theorem same_radial_matrix_jet (b : Basis Index ℂ Fiber8)
    (r : ℝ) (hr : 0 < r) (Y : Set E4) (hY : IsOpen Y) (y : E4) (hy : y ∈ Y)
    (a q : Joint → ℝ) (g : Fin 4 → Fin 4 → Joint → ℝ)
    (A : Fin 4 → Joint → Operator) (L V W₁ W₂ : Joint → Operator)
    (ha : ContDiffOn ℝ ∞ a (Metric.ball (0 : E4) r ×ˢ Y))
    (hq : ContDiffOn ℝ ∞ q (Metric.ball (0 : E4) r ×ˢ Y))
    (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) (Metric.ball (0 : E4) r ×ˢ Y))
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) (Metric.ball (0 : E4) r ×ˢ Y))
    (hL : ContDiffOn ℝ ∞ L (Metric.ball (0 : E4) r ×ˢ Y))
    (hV : ContDiffOn ℝ ∞ V (Metric.ball (0 : E4) r ×ˢ Y))
    (hW : ContDiffOn ℝ ∞ W₁ (Metric.ball (0 : E4) r ×ˢ Y))
    (hReadW₁ : ∀ z ∈ (Metric.ball (0 : E4) r ×ˢ Y),
      W₁ z = a z • ∫ s in (0 : ℝ)..1, sourceTerm q L (quadratic g A) V (s • z.1, z.2))
    (ha0 : a (0, y) = 1) (hq0 : q (0, y) = 2)
    (hda0 : ∀ i, slot i a (0, y) = 0) (hlap_a : jointLap a (0, y) = 2)
    (hg0 : ∀ i j, g i j (0, y) = if i = j then 1 else 0)
    (hA0 : ∀ i, A i (0, y) = 0) (hL0 : L (0, y) = 0)
    (hReadW₂ : W₂ (0, y) = (1 / 2 : ℝ) • jointLap W₁ (0, y) -
      (1 / 2 : ℝ) • (V (0, y) * W₁ (0, y))) :
    let R := matrixRead b
    let ΩM := fun i j : Fin 4 => R ((2 : ℝ) • slot i (A j) (0, y))
    let cScal := 2 + (1 / 6 : ℝ) * jointLap q (0, y)
    R (W₁ (0, y)) = (2 : ℝ) • (1 : Mat) - R (V (0, y)) ∧
    R (jointLap (quadratic g A) (0, y)) =
      (1 / 2 : ℝ) • (∑ i : Fin 4, ∑ j : Fin 4, ΩM i j * ΩM i j) ∧
    R (W₂ (0, y)) =
      (1 / 2 : ℝ) • (R (V (0, y)) * R (V (0, y))) - (2 : ℝ) • R (V (0, y)) -
      (1 / 6 : ℝ) • R (jointLap V (0, y)) +
      (1 / 12 : ℝ) • (∑ i : Fin 4, ∑ j : Fin 4, ΩM i j * ΩM i j) +
      cScal • (1 : Mat) + (1 / 6 : ℝ) • R (jointLap L (0, y)) := by
  intro R ΩM cScal
  let B := Metric.ball (0 : E4) r
  let O := B ×ˢ Y
  let Bsmall := Metric.ball (0 : E4) (r / 4)
  have hB : IsOpen B := Metric.isOpen_ball
  have hO : IsOpen O := hB.prod hY
  have hCenter : ((0 : E4), y) ∈ O := ⟨Metric.mem_ball_self hr, hy⟩
  have hSmall0 : (0 : E4) ∈ Bsmall := Metric.mem_ball_self (by linarith)
  have hSmall : Bsmall ⊆ B := Metric.ball_subset_ball (by linarith)
  let χ : ContDiffBump (0 : E4) :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have hSupp : tsupport (χ : E4 → ℝ) ⊆ B := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by change r / 2 < r; linarith)
  have hOne (x : E4) (hx : x ∈ Bsmall) : χ x = 1 :=
    χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have hsSmall : ∀ᶠ x in 𝓝 (0 : E4), x ∈ Bsmall := Metric.isOpen_ball.mem_nhds hSmall0
  let cutR (f : Joint → ℝ) (x : E4) : ℝ := χ x • f (x, y)
  let cutM (f : Joint → Operator) (x : E4) : Mat := χ x • R (f (x, y))
  have hcutR (f : Joint → ℝ) (hf : ContDiffOn ℝ ∞ f O) : ContDiff ℝ 2 (cutR f) :=
    (smooth_cut_slice hB hy χ hSupp hf).of_le (by simp)
  have hcutM (f : Joint → Operator) (hf : ContDiffOn ℝ ∞ f O) : ContDiff ℝ 2 (cutM f) :=
    (smooth_cut_slice hB hy χ hSupp (R.contDiff.comp_contDiffOn hf)).of_le (by simp)
  have hOnR (f : Joint → ℝ) (x : E4) (hx : x ∈ Bsmall) : cutR f x = f (x, y) := by
    change χ x • f (x, y) = _
    rw [hOne x hx, one_smul]
  have hOnM (f : Joint → Operator) (x : E4) (hx : x ∈ Bsmall) : cutM f x = R (f (x, y)) := by
    change χ x • R (f (x, y)) = _
    rw [hOne x hx, one_smul]
  have hGermR (f : Joint → ℝ) : cutR f =ᶠ[𝓝 0] (fun x : E4 => (ContinuousLinearMap.id ℝ ℝ) (f (x, y))) :=
    hsSmall.mono fun x hx => hOnR f x hx
  have hGermM (f : Joint → Operator) : cutM f =ᶠ[𝓝 0] (fun x : E4 => R (f (x, y))) :=
    hsSmall.mono fun x hx => hOnM f x hx
  let ag := cutR a
  let qg := cutR q
  let gg (i j : Fin 4) := cutR (g i j)
  let Ag (i : Fin 4) := cutM (A i)
  let Lg := cutM L
  let Vg := cutM V
  let Q := quadratic g A
  let Qg := quadratic gg Ag
  let f := sourceTerm q L Q V
  let fg := sourceTerm qg Lg Qg Vg
  let Ug := fun x : E4 => ag x • ∫ s in (0 : ℝ)..1, fg (s • x)
  let Om := fun i j : Fin 4 => (2 : ℝ) • deriv (fun t : ℝ => Ag j (ray i t)) 0
  let Cg := 2 + (1 / 6 : ℝ) * rayLap qg
  have hQ : ContDiffOn ℝ ∞ Q O :=
    ContDiffOn.sum (fun i _ => ContDiffOn.sum fun j _ => (hg i j).smul ((hA i).mul (hA j)))
  have hf : ContDiffOn ℝ ∞ f O :=
    (((hq.smul contDiffOn_const).add hL).add hQ).sub hV
  have hROne : R (1 : Operator) = 1 := matrixRead_one b
  have hRMul (T U : Operator) : R (T * U) = R T * R U := matrixRead_mul b T U
  have hQOn (x : E4) (hx : x ∈ Bsmall) : Qg x = R (Q (x, y)) := by
    change (∑ i : Fin 4, ∑ j : Fin 4, cutR (g i j) x • (cutM (A i) x * cutM (A j) x)) =
      R (∑ i : Fin 4, ∑ j : Fin 4, g i j (x, y) • (A i (x, y) * A j (x, y)))
    simp only [hOnR _ x hx, hOnM _ x hx, map_sum, map_smul, hRMul]
  have hfOn (x : E4) (hx : x ∈ Bsmall) : fg x = R (f (x, y)) := by
    change cutR q x • (1 : Mat) + cutM L x + Qg x - cutM V x =
      R (q (x, y) • (1 : Operator) + L (x, y) + Q (x, y) - V (x, y))
    simp only [hOnR _ x hx, hOnM _ x hx, hQOn x hx,
      map_sub, map_add, map_smul, hROne]
  have hUOn (x : E4) (hx : x ∈ Bsmall) : Ug x = R (W₁ (x, y)) := by
    have hRay (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) : s • x ∈ Bsmall := by
      have hs' : s ∈ Icc (0 : ℝ) 1 := by
        simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hs
      have hxNorm : ‖x‖ < r / 4 := by simpa only [Bsmall, Metric.mem_ball, dist_zero_right] using hx
      change dist (s • x) 0 < r / 4
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs'.1]
      exact (mul_le_of_le_one_left (norm_nonneg x) hs'.2).trans_lt hxNorm
    have hInt : IntervalIntegrable (fun s : ℝ => f (s • x, y)) volume 0 1 :=
      (hf.continuousOn.comp
        ((continuous_id.smul continuous_const).prodMk continuous_const).continuousOn
        (fun s hs => ⟨hSmall (hRay s hs), hy⟩)).intervalIntegrable
    rw [hReadW₁ (x, y) ⟨hSmall hx, hy⟩]
    change cutR a x • (∫ s in (0 : ℝ)..1, fg (s • x)) =
      R (a (x, y) • ∫ s in (0 : ℝ)..1, f (s • x, y))
    rw [map_smul, hOnR a x hx]
    exact congrArg (fun m : Mat => a (x, y) • m)
      ((intervalIntegral.integral_congr (fun s hs => hfOn (s • x) (hRay s hs))).trans
        (R.intervalIntegral_comp_comm hInt))
  run_tac do liftM (recordBoundary "SAME_CUT_RAY_INTEGRAL_AND_READOUT")
  have hda (i : Fin 4) : deriv (fun t : ℝ => ag (ray i t)) 0 = 0 :=
    (derivatives_of_same_ray hO hCenter (ContinuousLinearMap.id ℝ ℝ) a ha ag (hGermR a) i).1.trans (hda0 i)
  have hla : rayLap ag = 2 :=
    (same_rayLap hO hCenter (ContinuousLinearMap.id ℝ ℝ) a ha ag (hGermR a)).trans hlap_a
  have hA0g (i : Fin 4) : Ag i 0 = 0 := by
    change cutM (A i) 0 = 0
    rw [hOnM _ 0 hSmall0, hA0 i, map_zero]
  have hL0g : Lg 0 = 0 := by
    change cutM L 0 = 0
    rw [hOnM _ 0 hSmall0, hL0, map_zero]
  have hAGY :
      Ug 0 = (2 : ℝ) • (1 : Mat) - Vg 0 ∧
      rayLap Qg = (1 / 2 : ℝ) • (∑ i : Fin 4, ∑ j : Fin 4, Om i j * Om i j) ∧
      (1 / 2 : ℝ) • rayLap Ug - (1 / 2 : ℝ) • (Vg 0 * Ug 0) =
        (1 / 2 : ℝ) • (Vg 0 * Vg 0) - (2 : ℝ) • Vg 0 -
        (1 / 6 : ℝ) • rayLap Vg + (1 / 12 : ℝ) • (∑ i : Fin 4, ∑ j : Fin 4, Om i j * Om i j) +
        Cg • (1 : Mat) + (1 / 6 : ℝ) • rayLap Lg :=
    S4IdentityFilteredHeatCoefficient.radial_filtered_second_diagonal_jet
      ag qg gg Ag Lg Vg (hcutR a ha) (hcutR q hq) (fun i j => hcutR (g i j) (hg i j))
      (fun i => hcutM (A i) (hA i)) (hcutM L hL) (hcutM V hV)
      ((hOnR a 0 hSmall0).trans ha0) ((hOnR q 0 hSmall0).trans hq0) hda hla
      (fun i j => (hOnR (g i j) 0 hSmall0).trans (hg0 i j)) hA0g hL0g
  run_tac do liftM (recordBoundary "PUBLISHED_FILTERED_DIAGONAL_JET_ON_SAME_GERMS")
  have hU0 := hUOn 0 hSmall0
  have hV0 : Vg 0 = R (V (0, y)) := hOnM V 0 hSmall0
  have hLapU := same_rayLap hO hCenter R W₁ hW Ug (hsSmall.mono fun x hx => hUOn x hx)
  have hLapQ := same_rayLap hO hCenter R Q hQ Qg (hsSmall.mono fun x hx => hQOn x hx)
  have hLapV := same_rayLap hO hCenter R V hV Vg (hGermM V)
  have hLapL := same_rayLap hO hCenter R L hL Lg (hGermM L)
  have hOm (i j : Fin 4) : Om i j = ΩM i j := by
    change (2 : ℝ) • deriv (fun t : ℝ => Ag j (ray i t)) 0 = R ((2 : ℝ) • slot i (A j) (0, y))
    rw [map_smul, (derivatives_of_same_ray hO hCenter R (A j) (hA j) (Ag j) (hGermM (A j)) i).1]
  have hCg : Cg = cScal := by
    change 2 + (1 / 6 : ℝ) * rayLap qg = 2 + (1 / 6 : ℝ) * jointLap q (0, y)
    rw [same_rayLap hO hCenter (ContinuousLinearMap.id ℝ ℝ) q hq qg (hGermR q)]
    rfl
  have hU2 : R (W₂ (0, y)) = (1 / 2 : ℝ) • rayLap Ug - (1 / 2 : ℝ) • (Vg 0 * Ug 0) := by
    rw [hReadW₂, map_sub, map_smul, map_smul, hRMul, ← hLapU, ← hV0, ← hU0]
  refine ⟨hU0.symm.trans (hAGY.1.trans (by rw [hV0])), ?_, ?_⟩
  · rw [← hLapQ, hAGY.2.1]
    simp only [hOm]
  · rw [hU2, hAGY.2.2, hV0, hLapV, hLapL, hCg]
    simp only [hOm]

theorem the_local_actual_radial_second_coefficient_has_the_same_matrix_jet :
  let Z := E4 × E4;
  let F₈ := EuclideanSpace ℂ (Fin 8);
  let M := F₈ →L[ℂ] F₈;
  let I := (Fin 2 ⊕ Fin 2) × Fin 2;
  let MM := Matrix I I ℂ;
  let d := fun (i : Fin 4) (f : Z → M) (z : Z) =>
    fderiv ℝ f z (S4StereographicMetric.basis i, (0 : E4));
  let dR := fun (i : Fin 4) (f : Z → ℝ) (z : Z) =>
    fderiv ℝ f z (S4StereographicMetric.basis i, (0 : E4));
  ∀ (r : ℝ) (Y : Set E4), 0 < r → IsOpen Y →
  let Ω := Metric.ball (0 : E4) r ×ˢ Y;
  ∀ (b : Basis I ℂ F₈) (a : Z → ℝ) (A : Fin 4 → Z → M)
    (gInv : Fin 4 → Fin 4 → Z → ℝ) (LC : Fin 4 → Fin 4 → Fin 4 → Z → ℝ)
    (V : Z → M) (W : ℕ → Z → M),
    ContDiffOn ℝ ∞ a Ω →
    (∀ i j, ContDiffOn ℝ ∞ (gInv i j) Ω) →
    (∀ k i j, ContDiffOn ℝ ∞ (LC k i j) Ω) →
    (∀ i, ContDiffOn ℝ ∞ (A i) Ω) →
    ContDiffOn ℝ ∞ V Ω → ContDiffOn ℝ ∞ (W 1) Ω →
    (∀ z ∈ Ω, a z ≠ 0) →
  let q := fun z : Z => (a z)⁻¹ *
    (∑ i : Fin 4, ∑ j : Fin 4, gInv i j z *
      (dR i (dR j a) z - ∑ k : Fin 4, LC k i j z * dR k a z));
  let L := fun z : Z =>
    ∑ i : Fin 4, ∑ j : Fin 4, gInv i j z •
      (d i (A j) z + ((a z)⁻¹ * dR i a z) • A j z + ((a z)⁻¹ * dR j a z) • A i z -
        ∑ k : Fin 4, LC k i j z • A k z);
  let Q := fun z : Z => ∑ i : Fin 4, ∑ j : Fin 4, gInv i j z • (A i z * A j z);
  let f := fun z : Z => q z • (1 : M) + L z + Q z - V z;
    (∀ z ∈ Ω, W 0 z = a z • (1 : M) ∧
      W 1 z = a z • ∫ s in (0 : ℝ)..1, f (s • z.1,z.2)) →
    (∀ y ∈ Y, a (0,y) = 1 ∧ (∀ i, dR i a (0,y) = 0) ∧
      (∑ i : Fin 4, dR i (dR i a) (0,y)) = 2 ∧
      (∀ i j, gInv i j (0,y) = if i = j then 1 else 0) ∧
      (∀ i, A i (0,y) = (0 : M)) ∧ q (0,y) = 2 ∧ L (0,y) = (0 : M) ∧
      W 1 (0,y) = (2 : ℝ) • (1 : M) - V (0,y) ∧
      W 2 (0,y) = (1/2 : ℝ) • (∑ i : Fin 4, d i (d i (W 1)) (0,y)) -
        (1/2 : ℝ) • (V (0,y) * W 1 (0,y))) →
  let readM := fun (T : M) => LinearMap.toMatrixAlgEquiv b T.toLinearMap;
  let dLap := fun (T : Z → M) (z : Z) => ∑ i : Fin 4, d i (d i T) z;
  let ΩM := fun (i j : Fin 4) (z : Z) => readM ((2 : ℝ) • d i (A j) z);
  let cScal := fun z : Z => 2 + (1/6 : ℝ) * (∑ i : Fin 4, dR i (dR i q) z);
    ContDiffOn ℝ ∞ q Ω ∧ ContDiffOn ℝ ∞ L Ω ∧
    ∀ y ∈ Y,
      readM (W 0 (0,y)) = (1 : MM) ∧
      readM (W 1 (0,y)) = (2 : ℝ) • (1 : MM) - readM (V (0,y)) ∧
      readM (dLap Q (0,y)) =
        (1/2 : ℝ) • (∑ i : Fin 4, ∑ j : Fin 4, ΩM i j (0,y) * ΩM i j (0,y)) ∧
      readM (W 2 (0,y)) =
        (1/2 : ℝ) • (readM (V (0,y)) * readM (V (0,y))) - (2 : ℝ) • readM (V (0,y)) -
        (1/6 : ℝ) • readM (dLap V (0,y)) +
        (1/12 : ℝ) • (∑ i : Fin 4, ∑ j : Fin 4, ΩM i j (0,y) * ΩM i j (0,y)) +
        cScal (0,y) • (1 : MM) + (1/6 : ℝ) • readM (dLap L (0,y)) := by
  intro Z F₈ M I MM d dR r Y hr hY Ω b a A gInv LC V W ha hg hLC hA hV hW hNonzero q L Q f hW01 hCenter readM dLap ΩM cScal
  have hΩ : IsOpen Ω := Metric.isOpen_ball.prod hY
  have haInv : ContDiffOn ℝ ∞ (fun z => (a z)⁻¹) Ω := ha.inv hNonzero
  have hda (i : Fin 4) : ContDiffOn ℝ ∞ (dR i a) Ω := smooth_slot hΩ ha i
  have hq : ContDiffOn ℝ ∞ q Ω := by
    exact haInv.mul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (hg i j).mul ((smooth_slot hΩ (hda j) i).sub
        (ContDiffOn.sum fun k _ => (hLC k i j).mul (hda k))))
  have hL : ContDiffOn ℝ ∞ L Ω := by
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (hg i j).smul ((((smooth_slot hΩ (hA j) i).add ((haInv.mul (hda i)).smul (hA j))).add
        ((haInv.mul (hda j)).smul (hA i))).sub
          (ContDiffOn.sum fun k _ => (hLC k i j).smul (hA k)))
  refine ⟨hq, hL, ?_⟩
  intro y hy
  obtain ⟨ha0, hda0, hlap_a, hg0, hA0, hq0, hL0, _, hW₂⟩ := hCenter y hy
  have hz : (0, y) ∈ Ω := ⟨Metric.mem_ball_self hr, hy⟩
  have hW₀ : readM (W 0 (0, y)) = (1 : MM) := by
    change matrixRead b (W 0 (0, y)) = (1 : Mat)
    rw [(hW01 (0, y) hz).1, ha0, one_smul, matrixRead_one]
  have hJet :=
    same_radial_matrix_jet b r hr Y hY y hy a q gInv A L V (W 1) (W 2)
      ha hq hg hA hL hV hW (fun z hz => (hW01 z hz).2)
      ha0 hq0 hda0 hlap_a hg0 hA0 hL0 hW₂
  exact ⟨hW₀, hJet⟩

run_cmd recordBoundary "ACTUAL_LOCAL_RADIAL_COEFFICIENT_MATRIX_JETS"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameLocalRadialCoefficientMatrixJet
