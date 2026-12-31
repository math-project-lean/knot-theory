import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallActualWeakJetsHaveSmoothCoreDensity

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakBallEquationAcceptsTheSameSupportedWeakTests

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  let t ← IO.monoMsNow
  let err ← IO.getStderr
  err.putStrLn s!"B965_BOUNDARY {label} {t}"
  err.flush

run_cmd recordBoundary "SOURCE_BEGIN"

private abbrev E := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev B : Set E := Metric.ball (0 : E) 1
private abbrev K : Set E := Metric.ball (0 : E) (3 / 4)
private abbrev Kbar : Set E := Metric.closedBall (0 : E) (3 / 4)
private abbrev μ : Measure E := (volume : Measure E).restrict B
private abbrev F := Lp ℝ 2 μ
private abbrev A := PiLp 2 (fun _ : Fin 5 => F)
private abbrev d (f : E → ℝ) (i : Fin 4) (x : E) := fderiv ℝ f x (b i)
private abbrev val (a : A) : E → ℝ := (a 0 : F)
private abbrev grad (a : A) (i : Fin 4) : E → ℝ := (a i.succ : F)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
local instance : IsFiniteMeasure μ :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

private def Weak : Set A := {a | ∀ φ : E → ℝ,
  ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
  ∀ j : Fin 4, (∫ x, grad a j x * φ x ∂μ) = -(∫ x, val a x * d φ j x ∂μ)}

private def Smooth : Set A := {a | ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
  val a =ᵐ[μ] f ∧ ∀ j : Fin 4, grad a j =ᵐ[μ] d f j}

private theorem test_zero_outside {f : E → ℝ} {S : Set E} (hs : tsupport f ⊆ S)
    {x : E} (hx : x ∉ S) : f x = 0 := by
  by_contra h
  exact hx (hs (subset_closure h))

private theorem grad_zero_off {a : A} (ha : a ∈ Weak)
    (hSupport : ∀ᵐ x ∂μ, x ∉ K → val a x = 0) (j : Fin 4) :
    ∀ᵐ x ∂μ, x ∈ B \ Kbar → grad a j x = 0 := by
  let S := B \ Kbar
  have hS : IsOpen S := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hIntegrable : Integrable (grad a j) μ :=
    (Lp.memLp (a j.succ)).integrable (by norm_num)
  apply hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hIntegrable.locallyIntegrable.locallyIntegrableOn S)
  intro φ hφ hc hs
  have hWeak := ha φ hφ hc (hs.trans sdiff_subset) j
  have hd : tsupport (d φ j) ⊆ S := (tsupport_fderiv_apply_subset ℝ (b j)).trans hs
  have hZero : (fun x => val a x * d φ j x) =ᵐ[μ] (fun _ => 0) := by
    filter_upwards [hSupport] with x hx
    by_cases hIn : x ∈ K
    · have hOut : x ∉ S := fun hy =>
        hy.2 ((Metric.ball_subset_closedBall : K ⊆ Kbar) hIn)
      rw [test_zero_outside hd hOut, mul_zero]
    · rw [hx hIn, zero_mul]
  have hInt := integral_congr_ae hZero
  rw [integral_zero] at hInt
  rw [hInt, neg_zero] at hWeak
  simpa only [smul_eq_mul, mul_comm] using hWeak

private def cutoff : ContDiffBump (0 : E) :=
  { rIn := 7 / 8
    rOut := 15 / 16
    rIn_pos := by norm_num
    rIn_lt_rOut := by norm_num }

private abbrev χ : E → ℝ := cutoff

private theorem χ_support : tsupport χ ⊆ B := by
  rw [show tsupport χ = Metric.closedBall (0 : E) (15 / 16) from cutoff.tsupport_eq]
  exact Metric.closedBall_subset_ball (by norm_num)

private theorem χ_one {x : E} (hx : x ∈ Kbar) : χ x = 1 :=
  cutoff.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (by norm_num [cutoff]) hx)

private theorem χ_deriv_zero {x : E} (hx : x ∈ Kbar) (j : Fin 4) : d χ j x = 0 := by
  have hIn : x ∈ Metric.ball (0 : E) (7 / 8) :=
    Metric.closedBall_subset_ball (by norm_num) hx
  have hN : Metric.ball (0 : E) (7 / 8) ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hIn
  have he : χ =ᶠ[𝓝 x] Function.const E 1 :=
    Filter.Eventually.mono hN fun y hy => cutoff.one_of_mem_closedBall
      (Metric.ball_subset_closedBall hy)
  change fderiv ℝ χ x (b j) = 0
  rw [he.fderiv_eq, fderiv_const]
  rfl

private theorem dχ_continuous (j : Fin 4) : Continuous (d χ j) := by
  have hχ : ContDiff ℝ ∞ χ := cutoff.contDiff
  exact (hχ.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem d_product {c f : E → ℝ} (hc : ContDiff ℝ ∞ c) (hf : ContDiff ℝ ∞ f)
    (j : Fin 4) (x : E) :
    d (fun y => c y * f y) j x = c x * d f j x + f x * d c j x := by
  change fderiv ℝ (fun y => c y * f y) x (b j) = _
  rw [fderiv_fun_mul (hc.differentiable (by simp) x) (hf.differentiable (by simp) x)]
  rfl

run_cmd recordBoundary "DISTRIBUTIONAL_ZERO_AND_FIXED_CUTOFF_END"


private def multiplyLp (c : E → ℝ) (hc : MemLp c ⊤ μ) : F →L[ℝ] F :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ 2 2 (hc.toLp c)

private theorem multiplyLp_repr (c : E → ℝ) (hc : MemLp c ⊤ μ) (f : F) :
    (multiplyLp c hc f : E → ℝ) =ᵐ[μ] fun x => c x * f x := by
  have hMul : (multiplyLp c hc f : E → ℝ) =ᵐ[μ]
      fun x => (ContinuousLinearMap.mul ℝ ℝ) ((hc.toLp c) x) (f x) :=
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := (2 : ℝ≥0∞)) (hc.toLp c) f
  apply hMul.trans
  filter_upwards [hc.coeFn_toLp] with x hx
  change (hc.toLp c) x * f x = c x * f x
  rw [hx]

private theorem χ_boundedLp : MemLp χ ⊤ μ := by
  have hχ : ContDiff ℝ ∞ χ := cutoff.contDiff
  exact hχ.continuous.memLp_top_of_hasCompactSupport cutoff.hasCompactSupport μ

private theorem dχ_boundedLp (j : Fin 4) : MemLp (d χ j) ⊤ μ :=
  (dχ_continuous j).memLp_top_of_hasCompactSupport
    (cutoff.hasCompactSupport.fderiv_apply ℝ (b j)) μ

private def cutJet (a : A) : A :=
  WithLp.toLp 2 (Fin.cases (multiplyLp χ χ_boundedLp (a 0))
    (fun j => multiplyLp χ χ_boundedLp (a j.succ) + multiplyLp (d χ j) (dχ_boundedLp j) (a 0)))

private theorem coord_continuous (i : Fin 5) : Continuous (fun a : A => a i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 5 => F) i

private theorem cutJet_continuous : Continuous cutJet := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 5 => F)).comp
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero =>
      exact (multiplyLp χ χ_boundedLp).continuous.comp (coord_continuous 0)
  | succ j =>
      exact ((multiplyLp χ χ_boundedLp).continuous.comp (coord_continuous j.succ)).add
        ((multiplyLp (d χ j) (dχ_boundedLp j)).continuous.comp (coord_continuous 0))

private theorem cut_val (a : A) : val (cutJet a) =ᵐ[μ] fun x => χ x * val a x :=
  multiplyLp_repr _ _ _

private theorem cut_grad (a : A) (j : Fin 4) :
    grad (cutJet a) j =ᵐ[μ] fun x => χ x * grad a j x + d χ j x * val a x := by
  let p := multiplyLp χ χ_boundedLp (a j.succ)
  let q := multiplyLp (d χ j) (dχ_boundedLp j) (a 0)
  change ((p + q : F) : E → ℝ) =ᵐ[μ] _
  have hp : (p : E → ℝ) =ᵐ[μ] fun x => χ x * grad a j x := multiplyLp_repr _ _ _
  have hq : (q : E → ℝ) =ᵐ[μ] fun x => d χ j x * val a x := multiplyLp_repr _ _ _
  exact (Lp.coeFn_add p q).trans (hp.add hq)

private theorem cut_fixes_supported (a : A) (ha : a ∈ Weak)
    (hs : ∀ᵐ x ∂μ, x ∉ K → val a x = 0) : cutJet a = a := by
  have hμ : ∀ᵐ x ∂μ, x ∈ B := ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hoff {x : E} (hx : x ∉ Kbar) : x ∉ K := fun hIn =>
    hx ((Metric.ball_subset_closedBall : K ⊆ Kbar) hIn)
  apply PiLp.ext
  intro j
  cases j using Fin.cases with
  | zero =>
    apply Lp.ext
    filter_upwards [cut_val a, hs] with x hre hSupp
    change val (cutJet a) x = val a x
    rw [hre]
    by_cases hx : x ∈ Kbar
    · rw [χ_one hx, one_mul]
    · rw [hSupp (hoff hx), mul_zero]
  | succ j =>
    apply Lp.ext
    filter_upwards [cut_grad a j, hs, grad_zero_off ha hs j, hμ] with x hre hSupp hG hB
    change grad (cutJet a) j x = grad a j x
    rw [hre]
    by_cases hx : x ∈ Kbar
    · rw [χ_one hx, χ_deriv_zero hx j, one_mul, zero_mul, add_zero]
    · rw [hSupp (hoff hx), hG ⟨hB, hx⟩, mul_zero, mul_zero, add_zero]

private theorem compact_smooth_density (a : A) (ha : a ∈ Weak)
    (hs : ∀ᵐ x ∂μ, x ∉ K → val a x = 0) :
    ∃ (φ : ℕ → E → ℝ) (z : ℕ → A),
      (∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n) ∧ tsupport (φ n) ⊆ B) ∧
      (∀ n, val (z n) =ᵐ[μ] φ n) ∧
      (∀ n j, grad (z n) j =ᵐ[μ] d (φ n) j) ∧ Tendsto z atTop (𝓝 a) := by
  have hC : a ∈ closure Smooth :=
    OriginalUnitBallActualWeakJetsHaveSmoothCoreDensity.the_same_unit_ball_distributional_H1_jet_is_in_its_smooth_core_closure ha
  obtain ⟨z₀, hS, hT⟩ := mem_closure_iff_seq_limit.mp hC
  choose f hf hV hG using hS
  let φ := fun (n : ℕ) (x : E) => χ x * f n x
  let z := fun n => cutJet (z₀ n)
  refine ⟨φ, z, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨cutoff.contDiff.mul (hf n), cutoff.hasCompactSupport.mul_right,
      (tsupport_mul_subset_left (f := χ) (g := f n)).trans χ_support⟩
  · intro n
    apply (cut_val (z₀ n)).trans
    filter_upwards [hV n] with x hx
    change χ x * val (z₀ n) x = χ x * f n x
    rw [hx]
  · intro n j
    apply (cut_grad (z₀ n) j).trans
    filter_upwards [hV n, hG n j] with x hv hg
    change χ x * grad (z₀ n) j x + d χ j x * val (z₀ n) x =
      d (fun y => χ y * f n y) j x
    rw [hv, hg, d_product cutoff.contDiff (hf n)]
    ring
  · have h := (cutJet_continuous.tendsto a).comp hT
    rw [cut_fixes_supported a ha hs] at h
    exact h

private theorem represented_eLpNorm_tendsto {φ : ℕ → E → ℝ} {a : ℕ → F} {f : F}
    (hφ : ∀ n, (a n : E → ℝ) =ᵐ[μ] φ n) (hT : Tendsto a atTop (𝓝 f)) :
    Tendsto (fun n => eLpNorm (fun x => φ n x - f x) 2 μ) atTop (𝓝 0) := by
  have h := hT.edist (tendsto_const_nhds : Tendsto (fun _ : ℕ => f) atTop (𝓝 f))
  rw [edist_self] at h
  apply h.congr
  intro n
  rw [Lp.edist_def]
  exact eLpNorm_congr_ae ((hφ n).sub (Filter.EventuallyEq.rfl : (f : E → ℝ) =ᵐ[μ] f))

run_cmd recordBoundary "SAME_B950_COMPACT_SMOOTH_TEST_SEQUENCE_END"

private def EquationAt (D : E → Matrix (Fin 4) (Fin 4) ℝ) (u : A) (f : F) (v : A) : Prop :=
  (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, D x i j * grad u j x * grad v i x ∂μ) =
    -(∫ x, f x * val v x ∂μ)

private theorem equation_closed (D : E → Matrix (Fin 4) (Fin 4) ℝ) (M : ℝ)
    (hD : ∀ i j : Fin 4, AEStronglyMeasurable (fun x => D x i j) μ)
    (hBound : ∀ᵐ x ∂μ, ∀ i j : Fin 4, |D x i j| ≤ M) (u : A) (f : F) :
    IsClosed {v : A | EquationAt D u f v} := by
  have hCoeff (i j : Fin 4) : MemLp (fun x => D x i j) ⊤ μ :=
    memLp_top_of_bound (hD i j) M (hBound.mono fun x hx => by
      rw [Real.norm_eq_abs]
      exact hx i j)
  let w (i j : Fin 4) : F := multiplyLp (fun x => D x i j) (hCoeff i j) (u j.succ)
  have hPair (i j : Fin 4) :
      (fun v : A => ∫ x, D x i j * grad u j x * grad v i x ∂μ) =
        fun v => inner ℝ (w i j) (v i.succ) := by
    funext v
    rw [L2.inner_def]
    symm
    apply integral_congr_ae
    filter_upwards [multiplyLp_repr (fun x => D x i j) (hCoeff i j) (u j.succ)] with x hx
    rw [Real.inner_apply]
    change w i j x * grad v i x = _
    rw [show w i j x = D x i j * grad u j x from hx]
  have hLoad :
      (fun v : A => ∫ x, f x * val v x ∂μ) = fun v => inner ℝ f (v 0) := by
    funext v
    rw [L2.inner_def]
    simp only [Real.inner_apply]
  have hCL (i j : Fin 4) : Continuous (fun v : A => ∫ x, D x i j * grad u j x * grad v i x ∂μ) :=
    hPair i j ▸ continuous_const.inner (coord_continuous i.succ)
  have hCR : Continuous (fun v : A => ∫ x, f x * val v x ∂μ) := by
    rw [hLoad]
    exact continuous_const.inner (coord_continuous 0)
  apply isClosed_eq _ hCR.neg
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hCL i j

private theorem equation_of_representatives
    (D : E → Matrix (Fin 4) (Fin 4) ℝ) (u : A) (f : F)
    (hEq : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, D x i j * grad u j x * d φ i x ∂μ) =
        -(∫ x, f x * φ x ∂μ))
    {v : A} {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ B) (hV : val v =ᵐ[μ] φ)
    (hG : ∀ i, grad v i =ᵐ[μ] d φ i) : EquationAt D u f v := by
  unfold EquationAt
  have hL :
      (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, D x i j * grad u j x * grad v i x ∂μ) =
        (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, D x i j * grad u j x * d φ i x ∂μ) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    filter_upwards [hG i] with x hx
    rw [hx]
  have hR : (∫ x, f x * val v x ∂μ) = ∫ x, f x * φ x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hV] with x hx
    rw [hx]
  rw [hL, hR]
  exact hEq φ hφ hc hs

run_cmd recordBoundary "SAME_L2_MATRIX_AND_LOAD_EQUATION_CLOSED_END"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem the_same_weak_equation_accepts_all_actual_supported_weak_tests :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let B := Metric.ball (0 : E4) 1;
  let m : Measure E4 := volume;
  let μ := m.restrict B;
  let F := Lp ℝ 2 μ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let W := fun (u : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      ∀ j : Fin 4, (∫ x : E4, g j x * φ x ∂μ) = -(∫ x : E4, u x * d φ j x ∂μ);
  let X := fun (a : A) => ((a 0 : F) : E4 → ℝ);
  let G := fun (a : A) (j : Fin 4) => ((a j.succ : F) : E4 → ℝ);
  let K := Metric.ball (0 : E4) (3/4);
  ∀ (D : E4 → Matrix (Fin 4) (Fin 4) ℝ) (M : ℝ), 0 ≤ M →
    (∀ i j : Fin 4, AEStronglyMeasurable (fun x => D x i j) μ) →
    (∀ᵐ x : E4 ∂μ, ∀ i j : Fin 4, |D x i j| ≤ M) →
    ∀ (u : A) (f : F),
      (∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
        (∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, D x i j * G u j x * d φ i x ∂μ) =
          -(∫ x : E4, f x * φ x ∂μ)) →
      ∀ v : A, W (X v) (G v) → (∀ᵐ x : E4 ∂μ, x ∉ K → X v x = 0) →
        (∃ φ : ℕ → E4 → ℝ,
          (∀ k : ℕ, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k) ∧ tsupport (φ k) ⊆ B) ∧
          Tendsto (fun k => eLpNorm (fun x => φ k x - X v x) 2 μ) atTop (𝓝 0) ∧
          ∀ j : Fin 4, Tendsto (fun k => eLpNorm (fun x => d (φ k) j x - G v j x) 2 μ) atTop (𝓝 0)) ∧
        (∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, D x i j * G u j x * G v i x ∂μ) =
          -(∫ x : E4, f x * X v x ∂μ)
:= by
  intro E4 b₀ B₀ m₀ μ₀ F₀ A₀ d₀ W₀ X₀ G₀ K₀ D M _hM hD hBd u f hEq v hWeak hSupport
  have hW : v ∈ Weak := hWeak
  obtain ⟨φ, z, hSmooth, hVal, hGrad, hT⟩ := compact_smooth_density v hW hSupport
  refine ⟨⟨φ, hSmooth, ?_, ?_⟩, ?_⟩
  · exact represented_eLpNorm_tendsto hVal ((coord_continuous 0).tendsto v |>.comp hT)
  · intro j
    exact represented_eLpNorm_tendsto (fun n => hGrad n j)
      ((coord_continuous j.succ).tendsto v |>.comp hT)
  · have hClosed := equation_closed D M hD hBd u f
    have h : v ∈ {v : A | EquationAt D u f v} := hClosed.mem_of_tendsto hT (Eventually.of_forall fun n =>
      equation_of_representatives D u f hEq (hSmooth n).1 (hSmooth n).2.1 (hSmooth n).2.2
        (hVal n) (hGrad n))
    exact h

run_cmd recordBoundary "EXACT_ORIGINAL_SUPPORTED_TEST_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalWeakBallEquationAcceptsTheSameSupportedWeakTests
