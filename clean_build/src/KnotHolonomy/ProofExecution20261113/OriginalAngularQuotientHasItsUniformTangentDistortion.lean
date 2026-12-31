import KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingAngularMapHasPositiveCoverJacobian

noncomputable section
open Set Filter Function KnotHolonomy.ProofExecution20261113
open scoped BigOperators _root_.Topology ContDiff RealInnerProductSpace Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalAngularQuotientHasItsUniformTangentDistortion

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B852:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_75b44d07074f_B852_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B852" then
    IO.FS.withFile "B852_RESIDENT_BOUNDARIES.log" .append fun out => do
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

private def angularMap (n : ℕ) (x : E4) : E4 :=
  !₂[x 0, x 1, (normalMap n (z4 x)).re, (normalMap n (z4 x)).im]

private def regular : Set E4 := {x | z4 x ≠ 0}

private theorem z4_hasFDeriv (x : E4) : HasFDerivAt z4 z4CLM x := by
  rw [← z4CLM_coe]
  exact z4CLM.hasFDerivAt

private theorem angular_coordinate (n : ℕ) (x : E4) :
    z4 (angularMap n x) = normalMap n (z4 x) := Complex.re_add_im _

private theorem angular_derivatives (n : ℕ) (hSmooth : ContDiffOn ℝ ∞ (angularMap n) regular)
    (x : E4) (hx : x ∈ regular) (v : E4) :
    let D := fderiv ℝ (angularMap n) x;
    (D v) 0 = v 0 ∧ (D v) 1 = v 1 ∧
      z4 (D v) = fderiv ℝ (normalMap n) (z4 x) (z4 v) := by
  have hz : z4 x ≠ 0 := hx
  have hZSmooth : Continuous z4 := by
    rw [← z4CLM_coe]
    exact z4CLM.continuous
  have hOpen : IsOpen regular := isOpen_ne_fun hZSmooth continuous_const
  have hQ := ((hSmooth x hx).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hProj (i : Fin 4) :
      fderiv ℝ (fun y => angularMap n y i) x v = (fderiv ℝ (angularMap n) x v) i := by
    have h := ((coordinate i).hasFDerivAt.comp x hQ.hasFDerivAt).fderiv
    exact congrArg (fun L : E4 →L[ℝ] ℝ => L v) h
  have h0 : fderiv ℝ (fun y => angularMap n y 0) x v = v 0 :=
    congrArg (fun L : E4 →L[ℝ] ℝ => L v) ((coordinate 0).hasFDerivAt (x := x)).fderiv
  have h1 : fderiv ℝ (fun y => angularMap n y 1) x v = v 1 :=
    congrArg (fun L : E4 →L[ℝ] ℝ => L v) ((coordinate 1).hasFDerivAt (x := x)).fderiv
  refine ⟨(hProj 0).symm.trans h0, (hProj 1).symm.trans h1, ?_⟩
  have hN := (smooth_normalMap n hz).differentiableAt (by simp)
  have hL := congrArg (fun L : E4 →L[ℝ] ℂ => L v)
    (((z4_hasFDeriv (angularMap n x)).comp x hQ.hasFDerivAt).fderiv)
  change fderiv ℝ (z4 ∘ angularMap n) x v = z4CLM (fderiv ℝ (angularMap n) x v) at hL
  rw [z4CLM_coe] at hL
  have hR := congrArg (fun L : E4 →L[ℝ] ℂ => L v)
    ((hN.hasFDerivAt.comp x (z4_hasFDeriv x)).fderiv)
  change fderiv ℝ (normalMap n ∘ z4) x v =
    fderiv ℝ (normalMap n) (z4 x) (z4CLM v) at hR
  rw [z4CLM_coe] at hR
  have hComp : z4 ∘ angularMap n = normalMap n ∘ z4 := funext (angular_coordinate n)
  rw [hComp] at hL
  exact hL.symm.trans hR

run_cmd recordBoundary "ACTUAL_EUCLIDEAN_TANGENT_COORDINATES"


private theorem complex_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem norm_coordinates (v : E4) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + ‖z4 v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, complex_sq]
  simp [z4, Complex.mul_re, Complex.mul_im]
  ring

private theorem norm_rotated {u : ℂ} (hu : ‖u‖ = 1) (v : ℂ) : ‖star u * v‖ = ‖v‖ := by
  rw [norm_mul, Complex.star_def, Complex.norm_conj, hu, one_mul]

private theorem normalVariation_norm_sq (n : ℕ) {u : ℂ} (hu : ‖u‖ = 1) (v : ℂ) :
    ‖normalVariation n u v‖ ^ 2 =
      ‖v‖ ^ 2 + ((n : ℝ)^2 - 1) * ((star u) * v).im ^ 2 := by
  let a := star u * v
  have hA : ‖a‖ = ‖v‖ := norm_rotated hu v
  calc
    _ = a.re ^ 2 + ((n : ℝ) * a.im) ^ 2 := by
      change ‖u ^ n * ((a.re : ℂ) + (n : ℂ) * (a.im : ℂ) * Complex.I)‖ ^ 2 = _
      rw [norm_mul, norm_pow, hu, one_pow, one_mul, complex_sq]
      simp [Complex.mul_re, Complex.mul_im]
    _ = _ := by
      change a.re ^ 2 + ((n : ℝ) * a.im) ^ 2 = ‖v‖ ^ 2 + ((n : ℝ)^2 - 1) * a.im ^ 2
      rw [← hA, complex_sq]
      ring

private theorem angular_component_le {u : ℂ} (hu : ‖u‖ = 1) (v : E4) :
    ((star u) * z4 v).im ^ 2 ≤ ‖v‖ ^ 2 := by
  calc
    _ ≤ ‖star u * z4 v‖ ^ 2 := by
      rw [complex_sq]
      exact le_add_of_nonneg_left (sq_nonneg _)
    _ = ‖z4 v‖ ^ 2 := by rw [norm_rotated hu]
    _ ≤ ‖v‖ ^ 2 := by
      rw [norm_coordinates]
      exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem bounds_from_square (n : ℕ) (hn : 0 < n) (v w : E4) (a : ℝ)
    (hSquare : ‖w‖ ^ 2 = ‖v‖ ^ 2 + ((n : ℝ)^2 - 1) * a ^ 2)
    (hComponent : a ^ 2 ≤ ‖v‖ ^ 2) :
    ‖v‖ ≤ ‖w‖ ∧ ‖w‖ ≤ (n : ℝ) * ‖v‖ := by
  have hOne : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hn)
  have hCoeff : 0 ≤ (n : ℝ) ^ 2 - 1 := by nlinarith
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hSquare]
    exact le_add_of_nonneg_right (mul_nonneg hCoeff (sq_nonneg _))
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _))).mp
    rw [hSquare]
    calc
      _ ≤ ‖v‖ ^ 2 + ((n : ℝ)^2 - 1) * ‖v‖ ^ 2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hComponent hCoeff)
      _ = _ := by ring

private def roundLength (c : Bool) (x v : E4) : ℝ :=
  Real.sqrt (S4StereographicMetric.roundInner (S4StereographicMetric.sphereMap c x)
    (S4StereographicMetric.nativeTangent c x v) (S4StereographicMetric.nativeTangent c x v))

private theorem roundLength_value (c : Bool) (x v : E4) :
    roundLength c x v = S4StereographicMetric.conformalFactor x * ‖v‖ := by
  rw [roundLength, (S4StereographicMetric.native_metric c x v v).2.2,
    real_inner_self_eq_norm_sq, ← mul_pow]
  exact Real.sqrt_sq (mul_nonneg (S4StereographicMetric.conformalFactor_positive x).le
    (norm_nonneg _))

private theorem inverse_from_lower_bound (D : E4 →L[ℝ] E4) (hD : ∀ v, ‖v‖ ≤ ‖D v‖) :
    ∃ L : E4 →L[ℝ] E4, L.comp D = ContinuousLinearMap.id ℝ E4 ∧
      D.comp L = ContinuousLinearMap.id ℝ E4 ∧
      (∀ w, ‖L w‖ ≤ ‖w‖) := by
  have hInj : Injective D := by
    intro v w h
    have hh : D (v - w) = 0 := by rw [map_sub, h, sub_self]
    have hNorm := hD (v - w)
    rw [hh, norm_zero] at hNorm
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hNorm (norm_nonneg _)))
  have hSurj : Surjective D :=
    (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hInj
  let e := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hInj)
    (LinearMap.range_eq_top.mpr hSurj)
  let L : E4 →L[ℝ] E4 := e.symm.toContinuousLinearMap
  have hLeft (v : E4) : L (D v) = v := e.symm_apply_apply v
  have hRight (w : E4) : D (L w) = w := e.apply_symm_apply w
  refine ⟨L, ContinuousLinearMap.ext hLeft, ContinuousLinearMap.ext hRight, ?_⟩
  intro w
  exact (hD (L w)).trans_eq (congrArg norm (hRight w))

run_cmd recordBoundary "SHARP_SQUARE_BOUNDS_NATIVE_LENGTH_AND_BOUNDED_INVERSE"



theorem the_original_angular_quotient_has_its_uniform_tangent_distortion :
let E4 := S4StereographicMetric.E4;
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let unit := fun z : ℂ => z / (‖z‖ : ℂ);
let normal := fun (ν : ℕ) (z : ℂ) => (‖z‖ : ℂ) * unit z ^ ν;
let Q := fun (ν : ℕ) (x : E4) =>
  (!₂[x 0, x 1, (normal ν (z4 x)).re, (normal ν (z4 x)).im] : E4);
let roundLength := fun (c : Bool) (x v : E4) =>
  Real.sqrt (S4StereographicMetric.roundInner (S4StereographicMetric.sphereMap c x)
    (S4StereographicMetric.nativeTangent c x v) (S4StereographicMetric.nativeTangent c x v));
∀ (ν : ℕ), 0 < ν → ∀ x : E4, z4 x ≠ 0 →
  let D := fderiv ℝ (Q ν) x;
  let angular := fun v : E4 => ((star (unit (z4 x))) * z4 v).im;
  (∀ v : E4, (D v) 0 = v 0 ∧ (D v) 1 = v 1 ∧
    z4 (D v) = fderiv ℝ (normal ν) (z4 x) (z4 v) ∧
    ‖D v‖^2 = ‖v‖^2 + ((ν : ℝ)^2 - 1) * (angular v)^2) ∧
  (∀ v : E4, ‖v‖ ≤ ‖D v‖ ∧ ‖D v‖ ≤ (ν : ℝ) * ‖v‖) ∧
  ‖D‖ ≤ (ν : ℝ) ∧
  (∀ (c : Bool) (v : E4), roundLength c x v ≤ roundLength c (Q ν x) (D v) ∧
    roundLength c (Q ν x) (D v) ≤ (ν : ℝ) * roundLength c x v) ∧
  ∃ L : E4 →L[ℝ] E4,
    L.comp D = ContinuousLinearMap.id ℝ E4 ∧
    D.comp L = ContinuousLinearMap.id ℝ E4 ∧ ‖L‖ ≤ 1 ∧
    (∀ (c : Bool) (w : E4), roundLength c x (L w) ≤ roundLength c (Q ν x) w) := by
  intro E4₀ z4₀ unit normal Q length ν hν x hx D angle
  obtain ⟨hGeometry, hNormal⟩ :=
    OriginalRadiusPreservingAngularMapHasPositiveCoverJacobian.the_original_angular_map_has_its_positive_cover_jacobian
  have hSmooth : ContDiffOn ℝ ∞ (angularMap ν) regular := (hGeometry ν).1
  have hPoint (v : E4) : (D v) 0 = v 0 ∧ (D v) 1 = v 1 ∧
      z4 (D v) = fderiv ℝ (normalMap ν) (z4 x) (z4 v) :=
    angular_derivatives ν hSmooth x hx v
  have hu : ‖unitNormal (z4 x)‖ = 1 := norm_unitNormal hx
  have hSquare (v : E4) :
      ‖D v‖ ^ 2 = ‖v‖ ^ 2 + ((ν : ℝ)^2 - 1) * (angle v)^2 := by
    obtain ⟨h0, h1, hZ⟩ := hPoint v
    have hFD : fderiv ℝ (normalMap ν) (z4 x) (z4 v) =
        normalVariation ν (unitNormal (z4 x)) (z4 v) :=
      (hNormal ν hν).1 (z4 x) hx (z4 v)
    rw [norm_coordinates (D v), h0, h1, hZ, hFD, normalVariation_norm_sq ν hu,
      norm_coordinates v]
    change v 0 ^ 2 + v 1 ^ 2 +
        (‖z4 v‖ ^ 2 + ((ν : ℝ)^2 - 1) * ((star (unitNormal (z4 x))) * z4 v).im ^ 2) =
      v 0 ^ 2 + v 1 ^ 2 + ‖z4 v‖ ^ 2 + ((ν : ℝ)^2 - 1) * ((star (unitNormal (z4 x))) * z4 v).im ^ 2
    ring
  have hBounds (v : E4) : ‖v‖ ≤ ‖D v‖ ∧ ‖D v‖ ≤ (ν : ℝ) * ‖v‖ :=
    bounds_from_square ν hν v (D v) (angle v) (hSquare v) (angular_component_le hu v)
  have hScale : S4StereographicMetric.conformalFactor (angularMap ν x) =
      S4StereographicMetric.conformalFactor x := by
    have hNorm : ‖angularMap ν x‖ = ‖x‖ := (hGeometry ν).2 x
    unfold S4StereographicMetric.conformalFactor S4StereographicMetric.denominator
    rw [hNorm]
  have hp := (S4StereographicMetric.conformalFactor_positive x).le
  refine ⟨fun v => ⟨(hPoint v).1, (hPoint v).2.1, (hPoint v).2.2, hSquare v⟩,
    hBounds, ContinuousLinearMap.opNorm_le_bound D (Nat.cast_nonneg ν) (fun v => (hBounds v).2),
    ?_, ?_⟩
  · intro c v
    change roundLength c x v ≤ roundLength c (angularMap ν x) (D v) ∧
      roundLength c (angularMap ν x) (D v) ≤ (ν : ℝ) * roundLength c x v
    rw [roundLength_value, roundLength_value, hScale]
    constructor
    · exact mul_le_mul_of_nonneg_left (hBounds v).1 hp
    · rw [mul_left_comm (ν : ℝ)]
      exact mul_le_mul_of_nonneg_left (hBounds v).2 hp
  · obtain ⟨L, hLeft, hRight, hInv⟩ := inverse_from_lower_bound D (fun v => (hBounds v).1)
    refine ⟨L, hLeft, hRight, ContinuousLinearMap.opNorm_le_bound L zero_le_one (fun w => ?_), ?_⟩
    · simpa only [one_mul] using hInv w
    · intro c w
      change roundLength c x (L w) ≤ roundLength c (angularMap ν x) w
      rw [roundLength_value, roundLength_value, hScale]
      exact mul_le_mul_of_nonneg_left (hInv w) hp


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalAngularQuotientHasItsUniformTangentDistortion
