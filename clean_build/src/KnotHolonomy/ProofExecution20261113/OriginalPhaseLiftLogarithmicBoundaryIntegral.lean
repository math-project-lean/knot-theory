import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Set Filter MeasureTheory
open scoped Interval _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalPhaseLiftLogarithmicBoundaryIntegral

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B776:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0a06d9070b54_B776_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B776" then
    IO.FS.withFile "B776_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private theorem derivativeOfOriginalLift {a b t : ℝ} {z : ℝ → ℂ} {phaseLift : ℝ → ℝ}
    (ht : t ∈ Set.Ioo a b) (hzDiff : DifferentiableAt ℝ z t)
    (hPhase : ContinuousOn phaseLift (Set.Icc a b))
    (hExp : ∀ s ∈ Set.Icc a b, z s = Complex.exp (Complex.I * (phaseLift s : ℂ))) :
    HasDerivAt phaseLift (deriv z t / z t).im t ∧
      deriv z t / z t = ((deriv z t / z t).im : ℂ) * Complex.I := by
  have htClosed : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht
  have hClosed : Set.Icc a b ∈ 𝓝 t :=
    mem_of_superset (isOpen_Ioo.mem_nhds ht) Set.Ioo_subset_Icc_self
  have hNonzero : z t ≠ 0 := by rw [hExp t htClosed]; exact Complex.exp_ne_zero _
  have hAt : ContinuousAt phaseLift t := (hPhase t htClosed).continuousAt hClosed
  have hDeltaAt : ContinuousAt (fun s => phaseLift s - phaseLift t) t :=
    hAt.sub continuousAt_const
  have hDelta : Tendsto (fun s => phaseLift s - phaseLift t) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self] using hDeltaAt.tendsto
  have hSmall : ∀ᶠ s in 𝓝 t, phaseLift s - phaseLift t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    hDelta.eventually (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr Real.pi_div_two_pos, Real.pi_div_two_pos⟩)
  let v (s : ℝ) := (z s / z t).im
  have hBranch : phaseLift =ᶠ[𝓝 t] fun s => Real.arcsin (v s) + phaseLift t := by
    filter_upwards [hClosed, hSmall] with s hs hDiff
    have hQuot : z s / z t =
        Complex.exp (((phaseLift s - phaseLift t : ℝ) : ℂ) * Complex.I) := by
      rw [hExp s hs, hExp t htClosed, ← Complex.exp_sub, Complex.ofReal_sub]
      congr 1
      ring
    have hImag : v s = Real.sin (phaseLift s - phaseLift t) :=
      (congrArg Complex.im hQuot).trans (Complex.exp_ofReal_mul_I_im _)
    rw [hImag, Real.arcsin_sin hDiff.1.le hDiff.2.le, sub_add_cancel]
  have hvZero : v t = 0 := by simp [v, div_self hNonzero]
  have hv : HasDerivAt v (deriv z t / z t).im t := by
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hzDiff.hasDerivAt.div_const (z t))
  have hArcsin : HasDerivAt Real.arcsin 1 (v t) := by
    rw [hvZero]
    simpa using (Real.hasDerivAt_arcsin (x := (0 : ℝ)) (by norm_num) (by norm_num))
  have hLift : HasDerivAt phaseLift (deriv z t / z t).im t := by
    have h := ((hArcsin.comp t hv).add_const (phaseLift t))
    exact (by simpa only [Function.comp_apply, one_mul] using h :
      HasDerivAt (fun s => Real.arcsin (v s) + phaseLift t) (deriv z t / z t).im t)
      |>.congr_of_eventuallyEq hBranch
  refine ⟨hLift, ?_⟩
  have hGerm : z =ᶠ[𝓝 t] fun s => Complex.exp ((phaseLift s : ℂ) * Complex.I) := by
    filter_upwards [hClosed] with s hs
    rw [hExp s hs, mul_comm Complex.I (phaseLift s : ℂ)]
  have hValue : z t = Complex.exp ((phaseLift t : ℂ) * Complex.I) := hGerm.eq_of_nhds
  have hDz := ((hLift.ofReal_comp.mul_const Complex.I).cexp.congr_of_eventuallyEq hGerm).deriv
  calc
    deriv z t / z t = Complex.exp ((phaseLift t : ℂ) * Complex.I) *
        (((deriv z t / z t).im : ℂ) * Complex.I) / z t :=
      congrArg (fun w : ℂ => w / z t) hDz
    _ = _ := by
      rw [← hValue]
      exact mul_div_cancel_left₀ _ hNonzero

run_cmd recordBoundary "LOCAL_ARCSIN_DERIVATIVE_OF_THE_SAME_LIFT"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_original_phase_lift_gives_its_logarithmic_boundary_integral :
∀ (a b : ℝ), a < b →
  ∀ (O : Set ℝ) (z : ℝ → ℂ) (phaseLift : ℝ → ℝ),
    IsOpen O → Set.Icc a b ⊆ O →
    (∀ t ∈ O, DifferentiableAt ℝ z t) →
    ContinuousOn (deriv z) O →
    ContinuousOn phaseLift (Set.Icc a b) →
    (∀ t ∈ Set.Icc a b, z t = Complex.exp (Complex.I * (phaseLift t : ℂ))) →
  let logDeriv := fun t => deriv z t / z t;
  ContinuousOn logDeriv (Set.Icc a b) ∧
  (∀ t ∈ Set.Ioo a b, HasDerivAt phaseLift (logDeriv t).im t ∧
    logDeriv t = ((logDeriv t).im : ℂ) * Complex.I) ∧
  (∫ t in a..b, logDeriv t) = ((phaseLift b - phaseLift a : ℝ) : ℂ) * Complex.I ∧
  ∀ m : ℤ, phaseLift b - phaseLift a = 2 * Real.pi * (m : ℝ) →
    (Complex.I / (2 * (Real.pi : ℂ))) * (∫ t in a..b, logDeriv t) = -(m : ℂ) := by
  intro a b hab O z phaseLift _hOpen hSubset hDiff hDeriv hPhase hExp logDeriv
  have hNonzero (t : ℝ) (ht : t ∈ Set.Icc a b) : z t ≠ 0 := by
    rw [hExp t ht]
    exact Complex.exp_ne_zero _
  have hContZ : ContinuousOn z (Set.Icc a b) := by
    intro t ht
    exact (hDiff t (hSubset ht)).continuousAt.continuousWithinAt
  have hCont : ContinuousOn logDeriv (Set.Icc a b) :=
    (hDeriv.mono hSubset).div hContZ hNonzero
  have hInterior (t : ℝ) (ht : t ∈ Set.Ioo a b) :
      HasDerivAt phaseLift (logDeriv t).im t ∧
        logDeriv t = ((logDeriv t).im : ℂ) * Complex.I :=
    derivativeOfOriginalLift ht (hDiff t (hSubset (Set.Ioo_subset_Icc_self ht))) hPhase hExp
  let primitive (t : ℝ) : ℂ := (phaseLift t : ℂ) * Complex.I
  have hPrimitive : ContinuousOn primitive (Set.Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hPhase).mul continuousOn_const
  have hPrimitive' (t : ℝ) (ht : t ∈ Set.Ioo a b) : HasDerivAt primitive (logDeriv t) t := by
    obtain ⟨hLift,hLog⟩ := hInterior t ht
    rw [hLog]
    exact hLift.ofReal_comp.mul_const Complex.I
  have hFTC : (∫ t in a..b, logDeriv t) = primitive b - primitive a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hPrimitive hPrimitive'
      (hCont.intervalIntegrable_of_Icc hab.le)
  have hIntegral : (∫ t in a..b, logDeriv t) = ((phaseLift b - phaseLift a : ℝ) : ℂ) * Complex.I := by
    rw [hFTC, Complex.ofReal_sub]
    exact (sub_mul _ _ _).symm
  run_tac do liftM (recordBoundary "ORIGINAL_LOG_DERIVATIVE_AND_CLOSED_INTERVAL_FTC")
  refine ⟨hCont, hInterior, hIntegral, ?_⟩
  intro m hAdvance
  rw [hIntegral, hAdvance]
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc
    _ = (Complex.I * Complex.I) * (m : ℂ) := by field_simp [hπ]
    _ = -(m : ℂ) := by rw [Complex.I_mul_I, neg_one_mul]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalPhaseLiftLogarithmicBoundaryIntegral
