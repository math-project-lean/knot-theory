import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicGoodPart
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonBadPartExterior
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonWeakOneOne

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B340:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4a34821826ed_B340_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B340" then
    IO.FS.withFile "B340_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev μ : Measure E4 := volume

private abbrev L2Real := Lp ℝ 2 μ

private abbrev tailConstant : ℝ :=
  ((36 / (2 * Real.pi ^ 2)) * (32 : ℝ)) * (2 * μ.real (Metric.ball (0 : E4) 1))

private abbrev mass (f : E4 → ℝ) : ℝ := ∫ x : E4, |f x| ∂μ

private abbrev level (f : E4 → ℝ) (t : ℝ) : Set E4 := {x : E4 | t < |f x|}

private theorem tailConstant_nonneg : 0 ≤ tailConstant := by
  have hBall : 0 ≤ μ.real (Metric.ball (0 : E4) 1) := ENNReal.toReal_nonneg
  unfold tailConstant
  positivity

private theorem markov_real_strict (ν : Measure E4) (p : E4 → ℝ)
    (hp : Integrable p ν) (hNonneg : ∀ x, 0 ≤ p x) (s : ℝ) (hs : 0 < s) :
    ν {x : E4 | s < p x} ≤ ENNReal.ofReal ((∫ x : E4, p x ∂ν) / s) := by
  have hOfMeas : AEMeasurable (fun x : E4 => ENNReal.ofReal (p x)) ν :=
    hp.aemeasurable.ennreal_ofReal
  have hNonzero : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  calc
    _ ≤ ν {x : E4 | ENNReal.ofReal s ≤ ENNReal.ofReal (p x)} :=
      measure_mono (fun _ hx => ENNReal.ofReal_le_ofReal (le_of_lt hx))
    _ ≤ (∫⁻ x : E4, ENNReal.ofReal (p x) ∂ν) / ENNReal.ofReal s :=
      meas_ge_le_lintegral_div hOfMeas hNonzero ENNReal.ofReal_ne_top
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hp (Eventually.of_forall hNonneg),
        ENNReal.ofReal_div_of_pos hs]

private theorem l2_norm_sq (v : L2Real) (p : E4 → ℝ)
    (hp : (fun x : E4 => v x) =ᵐ[μ] p) :
    ‖v‖ ^ 2 = ∫ x : E4, |p x| ^ 2 ∂μ := by
  calc
    _ = inner ℝ v v := (real_inner_self_eq_norm_sq v).symm
    _ = ∫ x : E4, inner ℝ (v x) (v x) ∂μ := MeasureTheory.L2.inner_def v v
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hp] with x hx
      change v x = p x at hx
      rw [hx, Real.inner_apply, sq_abs, pow_two]

private theorem l2_level_bound (v : L2Real) (s : ℝ) (hs : 0 < s) :
    μ (level (fun x : E4 => v x) s) ≤ ENNReal.ofReal (‖v‖ ^ 2 / s ^ 2) := by
  have hIntegrable : Integrable (fun x : E4 => |v x| ^ 2) μ := by
    simpa only [sq_abs] using (Lp.memLp v).integrable_sq
  have hSub : level (fun x : E4 => v x) s ⊆ {x : E4 | s ^ 2 < |v x| ^ 2} :=
    fun x hx => (sq_lt_sq₀ hs.le (abs_nonneg (v x))).mpr hx
  have hNorm := l2_norm_sq v (fun x : E4 => v x) Filter.EventuallyEq.rfl
  calc
    _ ≤ μ {x : E4 | s ^ 2 < |v x| ^ 2} := measure_mono hSub
    _ ≤ ENNReal.ofReal ((∫ x : E4, |v x| ^ 2 ∂μ) / s ^ 2) :=
      markov_real_strict μ _ hIntegrable (fun x => sq_nonneg (|v x|)) _ (pow_pos hs _)
    _ = _ := by rw [← hNorm]

private theorem good_level_bound (T : L2Real →L[ℝ] L2Real) (hT : ‖T‖ ≤ 1)
    (g : E4 → ℝ) (hg : MemLp g 2 μ) (t m : ℝ) (ht : 0 < t)
    (hEnergy : (∫ x : E4, |g x| ^ 2 ∂μ) ≤ 16 * t * m) :
    μ (level (fun x : E4 => (T (hg.toLp g)) x) (t / 2)) ≤ ENNReal.ofReal (64 * (m / t)) := by
  let a := hg.toLp g
  have hNorm : ‖T a‖ ≤ ‖a‖ :=
    (T.le_opNorm a).trans (mul_le_of_le_one_left (norm_nonneg _) hT)
  have hSquare : ‖T a‖ ^ 2 ≤ 16 * t * m := by
    have hRaw : ‖T a‖ ^ 2 ≤ ‖a‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hNorm
    exact hRaw.trans ((l2_norm_sq a g hg.coeFn_toLp).trans_le hEnergy)
  calc
    _ ≤ ENNReal.ofReal (‖T a‖ ^ 2 / (t / 2) ^ 2) := l2_level_bound (T a) (t / 2) (half_pos ht)
    _ ≤ ENNReal.ofReal ((16 * t * m) / (t / 2) ^ 2) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hSquare (sq_nonneg _))
    _ = _ := by
      congr 1
      field_simp [ht.ne']
      ring

private theorem bad_exterior_level_bound (b : L2Real) (U : Set E4) (hU : MeasurableSet U)
    (t m : ℝ) (ht : 0 < t) (hInt : IntegrableOn (fun x : E4 => |b x|) Uᶜ μ)
    (hIntegral : (∫ x in Uᶜ, |b x| ∂μ) ≤ (2 * tailConstant) * m) :
    μ (level (fun x : E4 => b x) (t / 2) ∩ Uᶜ) ≤ ENNReal.ofReal ((4 * tailConstant) * (m / t)) := by
  have hMark : (μ.restrict Uᶜ) (level (fun x : E4 => b x) (t / 2)) ≤
      ENNReal.ofReal ((∫ x in Uᶜ, |b x| ∂μ) / (t / 2)) :=
    markov_real_strict (μ.restrict Uᶜ) (fun x : E4 => |b x|) hInt
      (fun x => abs_nonneg (b x)) (t / 2) (half_pos ht)
  rw [Measure.restrict_apply' hU.compl] at hMark
  calc
    _ ≤ ENNReal.ofReal ((∫ x in Uᶜ, |b x| ∂μ) / (t / 2)) := hMark
    _ ≤ ENNReal.ofReal (((2 * tailConstant) * m) / (t / 2)) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hIntegral (half_pos ht).le)
    _ = _ := by
      congr 1
      field_simp [ht.ne']
      ring

run_cmd recordBoundary "ACTUAL_L2_AND_EXTERIOR_L1_CHEBYSHEV_MARKOV_BOUNDS_END"

private theorem measure_split (T : L2Real →L[ℝ] L2Real) (f a : L2Real)
    (U : Set E4) (t : ℝ) :
    μ (level (fun x : E4 => (T f) x) t) ≤
      μ U + μ (level (fun x : E4 => (T a) x) (t / 2)) +
        μ (level (fun x : E4 => (T (f - a)) x) (t / 2) ∩ Uᶜ) := by
  let G := level (fun x : E4 => (T a) x) (t / 2)
  let B := level (fun x : E4 => (T (f - a)) x) (t / 2) ∩ Uᶜ
  have hAdd : T f = T a + T (f - a) := by
    calc
      T f = T (a + (f - a)) := by congr 1; abel
      _ = _ := map_add T _ _
  have hAE : (fun x : E4 => (T f) x) =ᵐ[μ] (fun x => (T a) x + (T (f - a)) x) := by
    rw [hAdd]
    exact Lp.coeFn_add (T a) (T (f - a))
  have hInside : level (fun x : E4 => (T f) x) t ≤ᵐ[μ] (U ∪ G) ∪ B := by
    filter_upwards [hAE] with x hx
    intro hLevel
    change t < |(T f) x| at hLevel
    by_cases hU : x ∈ U
    · exact Or.inl (Or.inl hU)
    by_cases hG : x ∈ G
    · exact Or.inl (Or.inr hG)
    have hSmall : |(T a) x| ≤ t / 2 := le_of_not_gt hG
    have hTriangle : |(T f) x| ≤ |(T a) x| + |(T (f - a)) x| := by
      change (T f) x = (T a) x + (T (f - a)) x at hx
      rw [hx]
      exact abs_add_le _ _
    have hLarge : t / 2 < |(T (f - a)) x| := by linarith
    exact Or.inr ⟨hLarge, hU⟩
  calc
    _ ≤ μ ((U ∪ G) ∪ B) := measure_mono_ae hInside
    _ ≤ μ (U ∪ G) + μ B := measure_union_le _ _
    _ ≤ μ U + μ G + μ B := add_le_add (measure_union_le _ _) le_rfl

private theorem assemble_weak_bound (T : L2Real →L[ℝ] L2Real) (hT : ‖T‖ ≤ 1)
    (f : L2Real) (g : E4 → ℝ) (hg : MemLp g 2 μ) (t : ℝ) (ht : 0 < t)
    (hGood : (∫ x : E4, |g x| ^ 2 ∂μ) ≤ 16 * t * mass (fun x : E4 => f x))
    {U : Set E4} (hU : MeasurableSet U)
    (hMass : μ U ≤ ENNReal.ofReal (625 * (mass (fun x : E4 => f x) / t)))
    (hBadInt : IntegrableOn (fun x : E4 => |(T (f - hg.toLp g)) x|) Uᶜ μ)
    (hBad : (∫ x in Uᶜ, |(T (f - hg.toLp g)) x| ∂μ) ≤
      (2 * tailConstant) * mass (fun x : E4 => f x)) :
    μ (level (fun x : E4 => (T f) x) t) ≤
      ENNReal.ofReal ((689 + 4 * tailConstant) * (mass (fun x : E4 => f x) / t)) := by
  let a := hg.toLp g
  let m := mass (fun x : E4 => f x)
  have hGoodLevel := good_level_bound T hT g hg t m ht hGood
  have hBadLevel := bad_exterior_level_bound (T (f - a)) U hU t m ht hBadInt hBad
  have hNonneg : 0 ≤ m / t :=
    div_nonneg (integral_nonneg (fun x => abs_nonneg (f x))) ht.le
  have h625 : 0 ≤ 625 * (m / t) := mul_nonneg (by norm_num) hNonneg
  have h64 : 0 ≤ 64 * (m / t) := mul_nonneg (by norm_num) hNonneg
  have hTail : 0 ≤ (4 * tailConstant) * (m / t) :=
    mul_nonneg (mul_nonneg (by norm_num) tailConstant_nonneg) hNonneg
  calc
    _ ≤ μ U + μ (level (fun x : E4 => (T a) x) (t / 2)) +
          μ (level (fun x : E4 => (T (f - a)) x) (t / 2) ∩ Uᶜ) :=
      measure_split T f a U t
    _ ≤ ENNReal.ofReal (625 * (m / t)) + ENNReal.ofReal (64 * (m / t)) +
        ENNReal.ofReal ((4 * tailConstant) * (m / t)) :=
      add_le_add (add_le_add hMass hGoodLevel) hBadLevel
    _ = _ := by
      rw [← ENNReal.ofReal_add h625 h64, ← ENNReal.ofReal_add (add_nonneg h625 h64) hTail]
      change ENNReal.ofReal (625 * (m / t) + 64 * (m / t) + (4 * tailConstant) * (m / t)) =
        ENNReal.ofReal ((689 + 4 * tailConstant) * (m / t))
      congr 1
      ring

run_cmd recordBoundary "ACTUAL_AE_UNION_AND_689_PLUS_4C_END"

theorem original_newton_hessian_weak_one_one :
    let μ : Measure E4 := volume;
      let H := Lp ℝ 2 μ;
      let A := (36 / (2 * Real.pi ^ 2)) * (32 : ℝ);
      let C := A * (2 * μ.real (Metric.ball (0 : E4) 1));
      ∀ i j : Fin 4, ∃ T : H →L[ℝ] H, ‖T‖ ≤ 1 ∧
        (∀ f : E4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ hf : MemLp f 2 μ,
          let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
          let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
          let u := fun x : E4 => ∫ y : E4, Φ y * f (x - y) ∂μ;
          (fun x : E4 => (T (hf.toLp f)) x) =ᵐ[μ] D (D u i) j) ∧
        ∀ f : H, Integrable (fun x : E4 => f x) μ → ∀ t : ℝ, 0 < t →
          μ {x : E4 | t < |T f x|} ≤ ENNReal.ofReal ((689 + 4 * C) *
            ((∫ y : E4, |f y| ∂μ) / t)) := by
  intro μ H A C i j
  obtain ⟨T, hNorm, hSmooth, hExterior⟩ :=
    KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonBadPartExterior.original_newton_dyadic_bad_part_exterior_bound
      i j
  refine ⟨T, hNorm, hSmooth, ?_⟩
  intro f hf t ht
  obtain ⟨g, hOff, hOn, hGInt, hGLp, _, _, hEnergy⟩ :=
    KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicGoodPart.original_dyadic_good_part_l2_bound
      (fun x : E4 => f x) hf t ht
  have hFLp : MemLp (fun x : E4 => f x) 2 μ := Lp.memLp f
  obtain ⟨hRegion, hMass, hBadInt, hBad⟩ :=
    hExterior (fun x : E4 => f x) g hf hGInt hFLp hGLp t ht hOff hOn
  have hCoe : hFLp.toLp (fun x : E4 => f x) = f := Lp.toLp_coeFn f hFLp
  rw [hCoe] at hBadInt hBad
  exact assemble_weak_bound T hNorm f g hGLp t ht hEnergy hRegion hMass hBadInt hBad

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonWeakOneOne
