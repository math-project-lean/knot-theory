import KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch
import KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingAngularMapHasPositiveCoverJacobian

noncomputable section
open Set Filter Function KnotHolonomy.ProofExecution20261113 Complex
open scoped BigOperators _root_.Topology ContDiff RealInnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalKillingLogDerivativeIsThePrescribedAngularResidue

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B849:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a2242b8c729b_B849_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B849" then
    IO.FS.withFile "B849_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E4 := S4StereographicMetric.E4

private def unitNormal (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

private def normalMap (n : ℕ) (z : ℂ) : ℂ :=
  (‖z‖ : ℂ) * unitNormal z ^ n

private def normalVariation (n : ℕ) (u v : ℂ) : ℂ :=
  let a := star u * v
  u ^ n * ((a.re : ℂ) + (n : ℂ) * (a.im : ℂ) * Complex.I)

private theorem norm_unitNormal {z : ℂ} (hz : z ≠ 0) : ‖unitNormal z‖ = 1 := by
  rw [unitNormal, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
  exact div_self (norm_ne_zero_iff.mpr hz)

private theorem norm_normalMap (n : ℕ) (z : ℂ) : ‖normalMap n z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz, normalMap]
  · rw [normalMap, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      norm_pow, norm_unitNormal hz, one_pow, mul_one]

private theorem smooth_radiusComplex {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun t : ℂ => (‖t‖ : ℂ)) z :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℂ hz)

private theorem smooth_unitNormal {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ unitNormal z := by
  unfold unitNormal
  simp only [div_eq_mul_inv]
  exact (contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := z)).mul
    ((smooth_radiusComplex hz).fun_inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)))

private theorem smooth_normalMap (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (normalMap n) z :=
  (smooth_radiusComplex hz).mul ((smooth_unitNormal hz).pow n)

private theorem radius_fderiv {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ (fun t : ℂ => ‖t‖) z v = (star (unitNormal z) * v).re := by
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hs := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (pow_ne_zero 2 hr)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hs
  rw [hs.fderiv]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply]
  rw [real_inner_eq_re_inner (𝕜 := ℂ), RCLike.inner_apply']
  change 1 / (2 * ‖z‖) * (2 * (star z * v).re) = _
  have hStar : star (unitNormal z) = star z / (‖z‖ : ℂ) := by
    rw [unitNormal, star_div₀, Complex.star_def, Complex.conj_ofReal]
  rw [hStar, div_mul_eq_mul_div₀ (star z) v (‖z‖ : ℂ), Complex.div_ofReal_re]
  field_simp

private theorem radiusComplex_fderiv {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ (fun t : ℂ => (‖t‖ : ℂ)) z v =
      (((star (unitNormal z) * v).re : ℝ) : ℂ) := by
  have hd := (contDiffAt_norm (𝕜 := ℂ) (n := ∞) hz).differentiableAt (by simp)
  have h := (Complex.ofRealCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  change fderiv ℝ (fun t : ℂ => (‖t‖ : ℂ)) z = _ at h
  rw [h]
  change ((fderiv ℝ (fun t : ℂ => ‖t‖) z v : ℝ) : ℂ) = _
  rw [radius_fderiv hz]

private theorem radius_mul_unitNormal (t : ℂ) : (‖t‖ : ℂ) * unitNormal t = t := by
  by_cases ht : t = 0
  · simp [ht, unitNormal]
  · rw [unitNormal, mul_comm, div_mul_cancel₀]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ht)

private def z4 (x : E4) : ℂ :=
  (x 2 : ℂ) + (x 3 : ℂ) * Complex.I

private def coordinate (i : Fin 4) : E4 →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 4 => ℝ) i

private def z4CLM : E4 →L[ℝ] ℂ :=
  (coordinate 2).smulRight (1 : ℂ) + (coordinate 3).smulRight Complex.I

private theorem z4CLM_coe : (z4CLM : E4 → ℂ) = z4 := by
  funext x
  change (x 2 : ℝ) • (1 : ℂ) + (x 3 : ℝ) • Complex.I = _
  simp [z4, Complex.real_smul]

private def angular (n : ℕ) (x : E4) : E4 :=
  !₂[x 0, x 1, (normalMap n (z4 x)).re, (normalMap n (z4 x)).im]


private abbrev K := Matrix (Fin 2) (Fin 2) ℂ

private def H : K := Matrix.diagonal ![Complex.I, -Complex.I]

private def regular : Set E4 := {x | z4 x ≠ 0}

private def eta (z v : ℂ) : ℝ := ((star z) * v).im / ‖z‖ ^ 2

private theorem eta_coordinates (x v : E4) :
    eta (z4 x) (z4 v) = ((-x 3) * v 2 + x 2 * v 3) / (x 2 ^ 2 + x 3 ^ 2) := by
  unfold eta
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [z4, Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.add_im,
    Complex.add_re, Complex.conj_im, Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, sub_zero, mul_one]
  ring

private theorem star_unitNormal (z : ℂ) :
    star (unitNormal z) = star z / (‖z‖ : ℂ) := by
  rw [unitNormal, star_div₀, Complex.star_def, Complex.conj_ofReal]

private theorem star_mul_of_norm_one (z : ℂ) (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', hz]
  norm_num

private theorem eta_unit (z v : ℂ) :
    eta z v = (star (unitNormal z) * v).im / ‖z‖ := by
  rw [eta, star_unitNormal, div_mul_eq_mul_div₀ (star z) v (‖z‖ : ℂ),
    Complex.div_ofReal_im, div_div, pow_two]

private theorem unit_fderiv {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ unitNormal z v = unitNormal z * Complex.I * (eta z v : ℂ) := by
  let r : ℂ := ‖z‖
  let u := unitNormal z
  let a := star u * v
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hrC : r ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hrDiff := (smooth_radiusComplex hz).differentiableAt (by simp)
  have huDiff := (smooth_unitNormal hz).differentiableAt (by simp)
  have hprod := (hrDiff.hasFDerivAt.mul huDiff.hasFDerivAt).fderiv
  have hFun : (fun t : ℂ => (‖t‖ : ℂ) * unitNormal t) = id := funext radius_mul_unitNormal
  change fderiv ℝ (fun t : ℂ => (‖t‖ : ℂ) * unitNormal t) z = _ at hprod
  rw [hFun, fderiv_id] at hprod
  have hp := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hprod.symm
  change r * fderiv ℝ unitNormal z v +
    u * fderiv ℝ (fun t : ℂ => (‖t‖ : ℂ)) z v = v at hp
  rw [radiusComplex_fderiv hz v] at hp
  change r * fderiv ℝ unitNormal z v + u * (a.re : ℂ) = v at hp
  have hUnit : u * star u = 1 := by
    rw [mul_comm]
    exact star_mul_of_norm_one u (norm_unitNormal hz)
  have hv : u * a = v := by
    change u * (star u * v) = v
    rw [← mul_assoc, hUnit, one_mul]
  have hImag : a - (a.re : ℂ) = (a.im : ℂ) * Complex.I := by
    rw [sub_eq_iff_eq_add, add_comm, Complex.re_add_im]
  have hAngle : r * (eta z v : ℂ) = (a.im : ℂ) := by
    change (‖z‖ : ℂ) * (eta z v : ℂ) = (a.im : ℂ)
    rw [← Complex.ofReal_mul, eta_unit]
    change ((‖z‖ * (a.im / ‖z‖) : ℝ) : ℂ) = (a.im : ℂ)
    rw [mul_comm ‖z‖, div_mul_cancel₀ _ hr]
  apply mul_left_cancel₀ hrC
  calc
    _ = v - u * (a.re : ℂ) := eq_sub_of_add_eq hp
    _ = u * (a - (a.re : ℂ)) := by rw [mul_sub, hv]
    _ = u * ((a.im : ℂ) * Complex.I) := by rw [hImag]
    _ = _ := by rw [← hAngle]; ring

run_cmd recordBoundary "ORIGINAL_ANGULAR_COORDINATES_AND_UNIT_DERIVATIVE"


private def phase (ell : ℕ) (z : ℂ) : ℂ := unitNormal z ^ ell
private def phaseInv (ell : ℕ) (z : ℂ) : ℂ := (phase ell z)⁻¹
private def rate (ell : ℕ) (z v : ℂ) : ℂ := (ell : ℂ) * Complex.I * (eta z v : ℂ)

private theorem phase_norm (ell : ℕ) {z : ℂ} (hz : z ≠ 0) : ‖phase ell z‖ = 1 := by
  rw [phase, norm_pow, norm_unitNormal hz, one_pow]

private theorem phase_ne (ell : ℕ) {z : ℂ} (hz : z ≠ 0) : phase ell z ≠ 0 :=
  norm_ne_zero_iff.mp ((phase_norm ell hz).trans_ne one_ne_zero)

private theorem phase_smooth (ell : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (phase ell) z :=
  (smooth_unitNormal hz).pow ell

private theorem phaseInv_smooth (ell : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (phaseInv ell) z :=
  (phase_smooth ell hz).fun_inv (phase_ne ell hz)

private theorem phase_fderiv (ell : ℕ) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ (phase ell) z v = phase ell z * rate ell z v := by
  rcases ell with _ | k
  · change fderiv ℝ (fun _ : ℂ => (1 : ℂ)) z v = _
    simp [phase, rate]
  · have hu := (smooth_unitNormal hz).differentiableAt (by simp)
    have h := (hu.hasFDerivAt.pow (k + 1)).fderiv
    change fderiv ℝ (phase (k + 1)) z = _ at h
    rw [h]
    change ((k + 1 : ℕ) • unitNormal z ^ (k + 1 - 1)) * fderiv ℝ unitNormal z v =
      unitNormal z ^ (k + 1) * ((k + 1 : ℕ) * Complex.I * (eta z v : ℂ))
    rw [unit_fderiv hz]
    simp only [Nat.add_sub_cancel, nsmul_eq_mul, pow_succ]
    ring

private theorem phaseInv_fderiv (ell : ℕ) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ (phaseInv ell) z v = -(phaseInv ell z * rate ell z v) := by
  have hp := (phase_smooth ell hz).differentiableAt (by simp)
  have h := ((hasFDerivAt_inv' (𝕜 := ℝ) (phase_ne ell hz)).comp z hp.hasFDerivAt).fderiv
  change fderiv ℝ (phaseInv ell) z = _ at h
  rw [h]
  change -((phase ell z)⁻¹ * fderiv ℝ (phase ell) z v * (phase ell z)⁻¹) = _
  rw [phase_fderiv ell hz]
  unfold phaseInv
  rw [← mul_assoc (phase ell z)⁻¹, inv_mul_cancel₀ (phase_ne ell hz), one_mul, mul_comm]

private def killingComplex (ell : ℕ) (z : ℂ) : K :=
  if z = 0 then 1 else Matrix.diagonal ![unitNormal z ^ (-(ell : ℤ)), unitNormal z ^ ell]

private def killing (ell : ℕ) : E4 → K := killingComplex ell ∘ z4

private theorem killingComplex_value (ell : ℕ) {z : ℂ} (hz : z ≠ 0) :
    killingComplex ell z = Matrix.diagonal ![phaseInv ell z, phase ell z] := by
  simp [killingComplex, phaseInv, phase, hz, zpow_neg]

private theorem killingComplex_germ (ell : ℕ) {z : ℂ} (hz : z ≠ 0) :
    killingComplex ell =ᶠ[𝓝 z] fun y => Matrix.diagonal ![phaseInv ell y, phase ell y] := by
  have hn : ∀ᶠ y : ℂ in 𝓝 z, y ≠ 0 :=
    (isOpen_ne : IsOpen {y : ℂ | y ≠ 0}).mem_nhds hz
  filter_upwards [hn] with y hy
  exact killingComplex_value ell hy

private theorem killingComplex_smooth (ell : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (killingComplex ell) z := by
  have hDiag : ContDiffAt ℝ ∞
      (fun y => Matrix.diagonal ![phaseInv ell y, phase ell y]) z := by
    refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
    fin_cases i <;> fin_cases j
    · simpa [Matrix.diagonal_apply] using phaseInv_smooth ell hz
    · simpa [Matrix.diagonal_apply] using
        (contDiffAt_const (c := (0 : ℂ)) (x := z) (𝕜 := ℝ) (n := ∞))
    · simpa [Matrix.diagonal_apply] using
        (contDiffAt_const (c := (0 : ℂ)) (x := z) (𝕜 := ℝ) (n := ∞))
    · simpa [Matrix.diagonal_apply] using phase_smooth ell hz
  exact hDiag.congr_of_eventuallyEq (killingComplex_germ ell hz)

private theorem diagonal_fderiv {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (v : ℂ) :
    fderiv ℝ (fun y => Matrix.diagonal ![f y,g y]) z v =
      Matrix.diagonal ![fderiv ℝ f z v, fderiv ℝ g z v] := by
  let DF := fderiv ℝ f z
  let DG := fderiv ℝ g z
  let L : ℂ →L[ℝ] K := ContinuousLinearMap.pi fun i : Fin 2 =>
    ContinuousLinearMap.pi fun j : Fin 2 => if i = j then ![DF,DG] i else 0
  have hL : HasFDerivAt (fun y => Matrix.diagonal ![f y,g y]) L z := by
    change HasFDerivAt (fun y (i j : Fin 2) => if i = j then ![f y,g y] i else 0)
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        ContinuousLinearMap.pi fun j : Fin 2 => if i = j then ![DF,DG] i else 0) z
    refine hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun j => ?_
    by_cases hij : i = j
    · simp only [ite_eq_left hij]
      fin_cases i
      · exact hf.hasFDerivAt
      · exact hg.hasFDerivAt
    · simp only [ite_eq_right hij]
      exact hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) z
  rw [hL.fderiv]
  ext i j
  change (if i = j then ![DF,DG] i else (0 : ℂ →L[ℝ] ℂ)) v =
    if i = j then ![DF v,DG v] i else 0
  by_cases hij : i = j
  · simp only [ite_eq_left hij]
    fin_cases i <;> rfl
  · simp only [ite_eq_right hij, zero_apply]

private theorem killingComplex_log (ell : ℕ) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    (killingComplex ell z).conjTranspose * fderiv ℝ (killingComplex ell) z v =
      (-(ell : ℝ) * eta z v) • H := by
  have df := (phaseInv_smooth ell hz).differentiableAt (by simp)
  have dg := (phase_smooth ell hz).differentiableAt (by simp)
  have h := (killingComplex_germ ell hz).fderiv_eq (𝕜 := ℝ)
  rw [killingComplex_value ell hz, h, diagonal_fderiv df dg v,
    phaseInv_fderiv ell hz, phase_fderiv ell hz, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  unfold H
  rw [← Matrix.diagonal_smul]
  apply congrArg Matrix.diagonal
  funext i
  have hP : star (phase ell z) * phase ell z = 1 :=
    star_mul_of_norm_one _ (phase_norm ell hz)
  have hPinv : star (phaseInv ell z) * phaseInv ell z = 1 := by
    apply star_mul_of_norm_one
    rw [phaseInv, norm_inv, phase_norm ell hz, inv_one]
  fin_cases i
  · change star (phaseInv ell z) * -(phaseInv ell z * rate ell z v) =
      (-(ell : ℝ) * eta z v) • Complex.I
    rw [mul_neg, ← mul_assoc, hPinv, one_mul, Complex.real_smul]
    unfold rate
    push_cast
    ring
  · change star (phase ell z) * (phase ell z * rate ell z v) =
      (-(ell : ℝ) * eta z v) • (-Complex.I)
    rw [← mul_assoc, hP, one_mul, Complex.real_smul]
    unfold rate
    push_cast
    ring

private theorem z4_hasFDeriv (x : E4) : HasFDerivAt z4 z4CLM x := by
  rw [← z4CLM_coe]
  exact z4CLM.hasFDerivAt

private theorem killing_smooth (ell : ℕ) : ContDiffOn ℝ ∞ (killing ell) regular := by
  intro x hx
  have hz : ContDiffAt ℝ ∞ z4 x := by
    rw [← z4CLM_coe]
    exact z4CLM.contDiff.contDiffAt
  exact ((killingComplex_smooth ell hx).comp x hz).contDiffWithinAt

private theorem killing_log (ell : ℕ) {x : E4} (hx : x ∈ regular) (v : E4) :
    (killing ell x).conjTranspose * fderiv ℝ (killing ell) x v =
      (-(ell : ℝ) * eta (z4 x) (z4 v)) • H := by
  have h := (((killingComplex_smooth ell hx).differentiableAt (by simp)).hasFDerivAt.comp x
    (z4_hasFDeriv x)).fderiv
  change fderiv ℝ (killing ell) x = _ at h
  rw [h]
  change (killingComplex ell (z4 x)).conjTranspose *
    fderiv ℝ (killingComplex ell) (z4 x) (z4CLM v) = _
  rw [z4CLM_coe]
  exact killingComplex_log ell hx (z4 v)

private theorem killing_inverse (ν ell : ℕ) (hEll : 0 < 2 * ell) (hLt : 2 * ell < ν) (x : E4) :
    (killing ell x).conjTranspose * killing ell x = 1 ∧
      killing ell x * (killing ell x).conjTranspose = 1 := by
  obtain ⟨_, _, _, _, _, _, hKill, _⟩ :=
    OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch.the_original_radius_preserving_killing_gauge_descends_its_actual_clutch
      ν ell hEll hLt E4
  have hg : killing ell x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := (hKill (z4 x)).1
  have hu := (Matrix.mem_specialUnitaryGroup_iff.mp hg).1
  exact ⟨Matrix.mem_unitaryGroup_iff'.mp hu, Matrix.mem_unitaryGroup_iff.mp hu⟩

run_cmd recordBoundary "ORIGINAL_KILLING_LOG_DIAGONAL_AND_ADJOINT_INVERSES"


private theorem angular_coordinate (n : ℕ) (x : E4) :
    z4 (angular n x) = normalMap n (z4 x) := Complex.re_add_im _

private theorem normal_eta (n : ℕ) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    eta (normalMap n z) (normalVariation n (unitNormal z) v) = (n : ℝ) * eta z v := by
  let a := star (unitNormal z) * v
  have hr : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hOutUnit : unitNormal (normalMap n z) = phase n z := by
    change (‖z‖ : ℂ) * phase n z / (‖normalMap n z‖ : ℂ) = _
    rw [norm_normalMap, mul_comm (‖z‖ : ℂ), mul_div_cancel_right₀ _ hr]
  have hMult : star (phase n z) * phase n z = 1 :=
    star_mul_of_norm_one _ (phase_norm n hz)
  rw [eta_unit (normalMap n z), hOutUnit, norm_normalMap, eta_unit z]
  change (star (phase n z) * (phase n z *
      ((a.re : ℂ) + (n : ℂ) * (a.im : ℂ) * Complex.I))).im / ‖z‖ =
    (n : ℝ) * (a.im / ‖z‖)
  rw [← mul_assoc, hMult, one_mul]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re,
    mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero]
  rw [mul_div_assoc]

private theorem angular_eta (n : ℕ) (hn : 0 < n) (x : E4) (hx : x ∈ regular) (v : E4) :
    z4 (angular n x) ≠ 0 ∧
      eta (z4 (angular n x)) (z4 (fderiv ℝ (angular n) x v)) = (n : ℝ) * eta (z4 x) (z4 v) := by
  have hz : z4 x ≠ 0 := hx
  have hZSmooth : Continuous z4 := by
    rw [← z4CLM_coe]
    exact z4CLM.continuous
  have hOpen : IsOpen regular := isOpen_ne_fun hZSmooth continuous_const
  obtain ⟨hGeometry, hDeriv⟩ :=
    OriginalRadiusPreservingAngularMapHasPositiveCoverJacobian.the_original_angular_map_has_its_positive_cover_jacobian
  have hSmooth : ContDiffOn ℝ ∞ (angular n) regular := (hGeometry n).1
  have hQ := ((hSmooth x hx).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hN := (smooth_normalMap n hz).differentiableAt (by simp)
  have hL := congrArg (fun L : E4 →L[ℝ] ℂ => L v)
    (((z4_hasFDeriv (angular n x)).comp x hQ.hasFDerivAt).fderiv)
  change fderiv ℝ (z4 ∘ angular n) x v = z4CLM (fderiv ℝ (angular n) x v) at hL
  rw [z4CLM_coe] at hL
  have hR := congrArg (fun L : E4 →L[ℝ] ℂ => L v)
    ((hN.hasFDerivAt.comp x (z4_hasFDeriv x)).fderiv)
  change fderiv ℝ (normalMap n ∘ z4) x v =
    fderiv ℝ (normalMap n) (z4 x) (z4CLM v) at hR
  rw [z4CLM_coe] at hR
  have hComp : z4 ∘ angular n = normalMap n ∘ z4 := funext (angular_coordinate n)
  rw [hComp] at hL
  have hFD : fderiv ℝ (normalMap n) (z4 x) (z4 v) =
    normalVariation n (unitNormal (z4 x)) (z4 v) := (hDeriv n hn).1 (z4 x) hz (z4 v)
  rw [angular_coordinate, hL.symm.trans (hR.trans hFD)]
  exact ⟨norm_ne_zero_iff.mp ((norm_normalMap n (z4 x)).trans_ne (norm_ne_zero_iff.mpr hz)),
    normal_eta n hz (z4 v)⟩

run_cmd recordBoundary "ACTUAL_ANGULAR_COVER_MULTIPLIES_ETA"



theorem the_original_Killing_log_derivative_is_the_prescribed_angular_residue :
let E4 := S4StereographicMetric.E4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let H : K := Matrix.diagonal ![Complex.I,-Complex.I];
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let O := {x : E4 | z4 x ≠ 0};
let unit := fun z : ℂ => z / (‖z‖ : ℂ);
let normal := fun (n : ℕ) (z : ℂ) => (‖z‖ : ℂ) * unit z ^ n;
let Q := fun (n : ℕ) (x : E4) =>
  (!₂[x 0, x 1, (normal n (z4 x)).re, (normal n (z4 x)).im] : E4);
let eta := fun (z v : ℂ) => ((star z) * v).im / ‖z‖^2;
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let omega := (ell : ℝ) / (ν : ℝ);
  let Kcomplex := fun z : ℂ =>
    if z = 0 then (1 : K) else Matrix.diagonal ![unit z ^ (-(ell : ℤ)), unit z ^ ell];
  let Killing : E4 → K := Kcomplex ∘ z4;
  ContDiffOn ℝ ∞ Killing O ∧
  (∀ x ∈ O, (Killing x).conjTranspose * Killing x = 1 ∧
    Killing x * (Killing x).conjTranspose = 1) ∧
  (∀ (x v : E4), eta (z4 x) (z4 v) =
    ((-x 3) * v 2 + x 2 * v 3) / (x 2 ^ 2 + x 3 ^ 2)) ∧
  ∀ x ∈ O, ∀ v : E4,
    z4 (Q ν x) ≠ 0 ∧
    eta (z4 (Q ν x)) (z4 (fderiv ℝ (Q ν) x v)) = (ν : ℝ) * eta (z4 x) (z4 v) ∧
    (Killing x).conjTranspose * fderiv ℝ Killing x v =
      (-(ell : ℝ) * eta (z4 x) (z4 v)) • H ∧
    (Killing x).conjTranspose * fderiv ℝ Killing x v =
      (-omega * eta (z4 (Q ν x)) (z4 (fderiv ℝ (Q ν) x v))) • H := by
  intro E4₀ K₀ H₀ z4₀ O unit normal Q eta₀ ν ell hEll hLt omega Kcomplex Killing
  change ContDiffOn ℝ ∞ (killing ell) regular ∧
    (∀ x ∈ regular, (killing ell x).conjTranspose * killing ell x = 1 ∧
      killing ell x * (killing ell x).conjTranspose = 1) ∧
    (∀ (x v : E4), eta (z4 x) (z4 v) =
      ((-x 3) * v 2 + x 2 * v 3) / (x 2 ^ 2 + x 3 ^ 2)) ∧ _
  refine ⟨killing_smooth ell, fun x _ => killing_inverse ν ell hEll hLt x, eta_coordinates, ?_⟩
  intro x hx v
  have hn : 0 < ν := lt_trans hEll hLt
  obtain ⟨hNonzero, hAngle⟩ := angular_eta ν hn x hx v
  have hLog := killing_log ell hx v
  refine ⟨hNonzero, hAngle, hLog, ?_⟩
  change (killing ell x).conjTranspose * fderiv ℝ (killing ell) x v =
    (-((ell : ℝ) / (ν : ℝ)) *
      eta (z4 (angular ν x)) (z4 (fderiv ℝ (angular ν) x v))) • H
  have hνR : (ν : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hScalar : -((ell : ℝ) / (ν : ℝ)) * ((ν : ℝ) * eta (z4 x) (z4 v)) =
      -(ell : ℝ) * eta (z4 x) (z4 v) := by
    field_simp
  rw [hAngle, hScalar]
  exact hLog


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalKillingLogDerivativeIsThePrescribedAngularResidue
