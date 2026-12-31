import KnotHolonomy.ProofExecution20261113.OriginalPlanarDiskBoundaryIntegral
import KnotHolonomy.ProofExecution20261113.OriginalPhaseLiftLogarithmicBoundaryIntegral

noncomputable section
open Set Filter MeasureTheory
open scoped Interval _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoDiskCurvatureIntegralIsNegativeEquatorWinding

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B781:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_314730b67860_B781_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Point := ℝ × ℝ
private def circle (t : ℝ) : Point := (Real.cos t, Real.sin t)
private def velocity (t : ℝ) : Point := (-Real.sin t, Real.cos t)
private def planeReflection (p : Point) : Point := (-p.1, p.2)

private theorem circle_in_disk (t : ℝ) : (circle t).1^2 + (circle t).2^2 ≤ 1 :=
  (Real.cos_sq_add_sin_sq t).le

private theorem reflected_circle_in_disk (t : ℝ) :
    (planeReflection (circle t)).1^2 + (planeReflection (circle t)).2^2 ≤ 1 := by
  change (-Real.cos t)^2 + (Real.sin t)^2 ≤ 1
  rw [neg_sq]
  exact (Real.cos_sq_add_sin_sq t).le

private theorem continuous_circle : Continuous circle :=
  Real.continuous_cos.prodMk Real.continuous_sin

private theorem continuous_velocity : Continuous velocity :=
  Real.continuous_sin.neg.prodMk Real.continuous_cos

private theorem continuous_reflect : Continuous planeReflection :=
  continuous_fst.neg.prodMk continuous_snd

private theorem continuous_pullback
    (A : Point → Point →L[ℝ] ℂ) (O : Set Point)
    (hA : ∀ x ∈ O, DifferentiableAt ℝ A x)
    (c v : ℝ → Point) (hc : Continuous c) (hv : Continuous v) (hMem : ∀ t, c t ∈ O) :
    Continuous (fun t => A (c t) (v t)) := by
  have h : Continuous (fun t => A (c t)) := continuous_iff_continuousAt.mpr
    (fun t => (hA (c t) (hMem t)).continuousAt.comp hc.continuousAt)
  exact h.clm_apply hv

private theorem reflect_on_lower (t : ℝ) :
    planeReflection (circle t) = circle (-Real.pi - t) ∧
      planeReflection (velocity t) = -velocity (-Real.pi - t) := by
  have ht : -Real.pi - t = -(t + Real.pi) := by ring
  have hc : Real.cos (-Real.pi - t) = -Real.cos t := by
    rw [ht, Real.cos_neg, Real.cos_add_pi]
  have hs : Real.sin (-Real.pi - t) = Real.sin t := by
    rw [ht, Real.sin_neg, Real.sin_add_pi, neg_neg]
  constructor
  · change (-Real.cos t, Real.sin t) = (Real.cos (-Real.pi - t), Real.sin (-Real.pi - t))
    rw [hc, hs]
  · change (-(-Real.sin t), Real.cos t) = (-(-Real.sin (-Real.pi - t)), -Real.cos (-Real.pi - t))
    simp only [hc, hs, neg_neg]

private theorem reflect_on_upper (t : ℝ) :
    planeReflection (circle t) = circle (Real.pi - t) ∧
      planeReflection (velocity t) = -velocity (Real.pi - t) := by
  simp [circle, velocity, planeReflection, Real.cos_pi_sub, Real.sin_pi_sub]

private theorem reflected_interval (f g : ℝ → ℂ) (a b : ℝ)
    (h : ∀ t : ℝ, g t = -f (a + b - t)) :
    (∫ t in a..b, g t) = -(∫ t in a..b, f t) := by
  calc
    _ = ∫ t in a..b, -f (a + b - t) := intervalIntegral.integral_congr (fun t _ => h t)
    _ = -(∫ t in a..b, f t) := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left f (a+b),
        add_sub_cancel_right, add_sub_cancel_left]

private theorem reflected_boundary_integral
    (A : Point → Point →L[ℝ] ℂ)
    (hPlain : Continuous (fun t => A (circle t) (velocity t)))
    (hReflected : Continuous (fun t => A (planeReflection (circle t)) (planeReflection (velocity t)))) :
    (∫ t in (-Real.pi)..Real.pi, A (planeReflection (circle t)) (planeReflection (velocity t))) =
      -(∫ t in (-Real.pi)..Real.pi, A (circle t) (velocity t)) := by
  let f := fun t => A (circle t) (velocity t)
  let g := fun t => A (planeReflection (circle t)) (planeReflection (velocity t))
  have hLo : (∫ t in (-Real.pi)..0, g t) = -(∫ t in (-Real.pi)..0, f t) := by
    apply reflected_interval
    intro t
    obtain ⟨hp, hv⟩ := reflect_on_lower t
    simp only [g, f, add_zero, hp, hv, map_neg]
  have hHi : (∫ t in (0 : ℝ)..Real.pi, g t) = -(∫ t in (0 : ℝ)..Real.pi, f t) := by
    apply reflected_interval
    intro t
    obtain ⟨hp, hv⟩ := reflect_on_upper t
    simp only [g, f, zero_add, hp, hv, map_neg]
  have hG := intervalIntegral.integral_add_adjacent_intervals
    (hReflected.intervalIntegrable (μ := volume) (-Real.pi) 0) (hReflected.intervalIntegrable (μ := volume) 0 Real.pi)
  have hF := intervalIntegral.integral_add_adjacent_intervals
    (hPlain.intervalIntegrable (μ := volume) (-Real.pi) 0) (hPlain.intervalIntegrable (μ := volume) 0 Real.pi)
  change (∫ t in (-Real.pi)..Real.pi, g t) = -(∫ t in (-Real.pi)..Real.pi, f t)
  rw [← hG, ← hF, hLo, hHi]
  abel

run_cmd recordBoundary "ORIGINAL_REFLECTED_BOUNDARY_ORIENTATION_CHECKED"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_original_two_disk_curvature_integral_is_negative_equator_winding :
let X := ℝ × ℝ;
let disk := {x : X | x.1^2 + x.2^2 ≤ 1};
let e := fun t : ℝ => (Real.cos t, Real.sin t);
let v := fun t : ℝ => (-Real.sin t, Real.cos t);
let reflect := fun x : X => (-x.1,x.2);
let J := Set.Icc (-Real.pi) Real.pi;
let curl := fun (A : X → X →L[ℝ] ℂ) (x : X) =>
  fderiv ℝ A x (1,0) (0,1) - fderiv ℝ A x (0,1) (1,0);
∀ (Ozero Oinfty : Set X) (Azero Ainfty : X → X →L[ℝ] ℂ),
  IsOpen Ozero → disk ⊆ Ozero →
  (∀ x ∈ Ozero, DifferentiableAt ℝ Azero x) → ContinuousOn (fderiv ℝ Azero) Ozero →
  IsOpen Oinfty → disk ⊆ Oinfty →
  (∀ x ∈ Oinfty, DifferentiableAt ℝ Ainfty x) → ContinuousOn (fderiv ℝ Ainfty) Oinfty →
∀ (T : Set ℝ) (z : ℝ → ℂ) (phase : ℝ → ℝ),
  IsOpen T → J ⊆ T →
  (∀ t ∈ T, DifferentiableAt ℝ z t) → ContinuousOn (deriv z) T →
  ContinuousOn phase J →
  (∀ t ∈ J, z t = Complex.exp (Complex.I * (phase t : ℂ))) →
  (∀ t ∈ J, Azero (e t) (v t) - Ainfty (reflect (e t)) (reflect (v t)) = deriv z t / z t) →
  let total := (∫ x in disk, curl Azero x ∂(volume : Measure X)) +
    (∫ x in disk, curl Ainfty x ∂(volume : Measure X));
  IntegrableOn (curl Azero) disk (volume : Measure X) ∧
  IntegrableOn (curl Ainfty) disk (volume : Measure X) ∧
  total = (∫ t in (-Real.pi)..Real.pi, deriv z t / z t) ∧
  ∀ m : ℤ, phase Real.pi - phase (-Real.pi) = 2 * Real.pi * (m : ℝ) →
    (Complex.I / (2 * (Real.pi : ℂ))) * total = -(m : ℂ)
:= by
  run_tac do liftM (recordBoundary "EXACT_PUBLIC_PROOF_ENTER")
  intro X disk e v reflect J curl Ozero Oinfty Azero Ainfty hOz hDz hDfz hCz hOi hDi hDfi hCi
    T z phase hT hJT hDzFun hCzFun hPhase hExp hTransition total
  have hStokesZ := OriginalPlanarDiskBoundaryIntegral.original_planar_disk_curl_is_its_positive_boundary_integral
    ℂ 1 zero_lt_one Ozero Azero hOz (by simpa only [one_pow] using hDz) hDfz hCz
  have hStokesI := OriginalPlanarDiskBoundaryIntegral.original_planar_disk_curl_is_its_positive_boundary_integral
    ℂ 1 zero_lt_one Oinfty Ainfty hOi (by simpa only [one_pow] using hDi) hDfi hCi
  have hIntegrableZ : IntegrableOn (curl Azero) disk (volume : Measure X) := by
    simpa only [one_pow] using hStokesZ.1
  have hIntegrableI : IntegrableOn (curl Ainfty) disk (volume : Measure X) := by
    simpa only [one_pow] using hStokesI.1
  have hDiskZ : (∫ x in disk, curl Azero x ∂(volume : Measure X)) =
      ∫ t in (-Real.pi)..Real.pi, Azero (e t) (v t) := by
    simpa only [one_pow, one_mul, neg_one_mul] using hStokesZ.2.2
  have hDiskI : (∫ x in disk, curl Ainfty x ∂(volume : Measure X)) =
      ∫ t in (-Real.pi)..Real.pi, Ainfty (e t) (v t) := by
    simpa only [one_pow, one_mul, neg_one_mul] using hStokesI.2.2
  run_tac do liftM (recordBoundary "ACTUAL_TWO_DISK_STOKES_LINKED")
  have hZ : Continuous (fun t => Azero (e t) (v t)) :=
    continuous_pullback Azero Ozero hDfz circle velocity continuous_circle continuous_velocity
      (fun t => hDz (circle_in_disk t))
  have hI : Continuous (fun t => Ainfty (e t) (v t)) :=
    continuous_pullback Ainfty Oinfty hDfi circle velocity continuous_circle continuous_velocity
      (fun t => hDi (circle_in_disk t))
  have hR : Continuous (fun t => Ainfty (reflect (e t)) (reflect (v t))) :=
    continuous_pullback Ainfty Oinfty hDfi (planeReflection ∘ circle)
      (planeReflection ∘ velocity)
      (continuous_reflect.comp continuous_circle) (continuous_reflect.comp continuous_velocity)
      (fun t => hDi (reflected_circle_in_disk t))
  have hReflection :
      (∫ t in (-Real.pi)..Real.pi, Ainfty (reflect (e t)) (reflect (v t))) =
        -(∫ t in (-Real.pi)..Real.pi, Ainfty (e t) (v t)) :=
    reflected_boundary_integral Ainfty hI hR
  have hab : -Real.pi < Real.pi := neg_lt_self Real.pi_pos
  have hSum : total = ∫ t in (-Real.pi)..Real.pi, deriv z t / z t := by
    calc
      _ = (∫ t in (-Real.pi)..Real.pi, Azero (e t) (v t)) +
          ∫ t in (-Real.pi)..Real.pi, Ainfty (e t) (v t) := by
        change (∫ x in disk, curl Azero x ∂(volume : Measure X)) +
          (∫ x in disk, curl Ainfty x ∂(volume : Measure X)) = _
        rw [hDiskZ, hDiskI]
      _ = ∫ t in (-Real.pi)..Real.pi, (Azero (e t) (v t) -
          Ainfty (reflect (e t)) (reflect (v t))) := by
        rw [intervalIntegral.integral_sub (hZ.intervalIntegrable _ _) (hR.intervalIntegrable _ _),
          hReflection, sub_neg_eq_add]
      _ = _ := intervalIntegral.integral_congr
        (fun t ht => hTransition t (by simpa only [uIcc_of_le hab.le] using ht))
  run_tac do liftM (recordBoundary "ACTUAL_EQUATOR_LOG_DERIVATIVE_LINKED")
  have hLift := OriginalPhaseLiftLogarithmicBoundaryIntegral.the_original_phase_lift_gives_its_logarithmic_boundary_integral
    (-Real.pi) Real.pi hab T z phase hT hJT hDzFun hCzFun hPhase hExp
  refine ⟨hIntegrableZ, hIntegrableI, hSum, ?_⟩
  intro m hm
  rw [hSum]
  exact hLift.2.2.2 m hm

run_cmd recordBoundary "ORIGINAL_NEGATIVE_WINDING_THEOREM_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalTwoDiskCurvatureIntegralIsNegativeEquatorWinding
