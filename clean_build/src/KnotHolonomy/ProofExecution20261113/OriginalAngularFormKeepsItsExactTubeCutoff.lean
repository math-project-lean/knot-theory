import KnotHolonomy.ProofExecution20261113.OriginalKillingLogDerivativeIsThePrescribedAngularResidue
import KnotHolonomy.ProofExecution20261113.OriginalTubeCoversTheFixedAxisWithItsExactRetraction
import KnotHolonomy.ProofExecution20261113.OriginalFixedAxisHasTheControlledAngularReferenceCutoff

noncomputable section
open Set Filter Function Manifold Bundle KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalAngularFormKeepsItsExactTubeCutoff

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B903:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B849_B887_B900"

private def tubeCut (χ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < 0 then 1 else if Real.pi / 2 ≤ t then 0 else χ (Real.sin t)

private theorem tubeCut_inner (χ : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (Real.pi / 2)) :
    tubeCut χ t = χ (Real.sin t) := by
  simp [tubeCut, not_lt_of_ge ht.1, not_le_of_gt ht.2]

private theorem tubeCut_properties (ε : ℝ) (χ : ℝ → ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (hχ : ContDiff ℝ ∞ χ) (hRange : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1)
    (hFlat : ∀ t : ℝ, |t| ≤ ε / 4 → χ t = 1) (hSupp : tsupport χ ⊆ Icc (-ε / 2) (ε / 2)) :
    ∃ a c : ℝ, 0 < a ∧ a < c ∧ c < Real.pi / 2 ∧ Real.sin a = ε / 4 ∧
      Real.sin c = 3 * ε / 4 ∧ ContDiff ℝ ∞ (tubeCut χ) ∧
      (∀ t, 0 ≤ tubeCut χ t ∧ tubeCut χ t ≤ 1) ∧ (∀ t ≤ a, tubeCut χ t = 1) ∧
      (∀ t ≥ c, tubeCut χ t = 0) := by
  let a := Real.arcsin (ε / 4)
  let c := Real.arcsin (3 * ε / 4)
  have haMem : ε / 4 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hcMem : 3 * ε / 4 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ha : 0 < a := Real.arcsin_pos.mpr (by linarith)
  have hac : a < c := Real.strictMonoOn_arcsin haMem hcMem (by linarith)
  have hc : c < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by linarith)
  have haS : Real.sin a = ε / 4 := Real.sin_arcsin' haMem
  have hcS : Real.sin c = 3 * ε / 4 := Real.sin_arcsin' hcMem
  have hZero (u : ℝ) (hu : ε / 2 < u) : χ u = 0 := by
    by_contra hn
    have hm : u ∈ tsupport χ := subset_closure (show u ∈ Function.support χ from hn)
    exact (not_le_of_gt hu) (hSupp hm).2
  have hLeft (t : ℝ) (ht : t ≤ a) : tubeCut χ t = 1 := by
    by_cases ht0 : t < 0
    · simp [tubeCut, ht0]
    · have ht' : t ∈ Ico (0 : ℝ) (Real.pi / 2) := ⟨le_of_not_gt ht0, ht.trans_lt (hac.trans hc)⟩
      rw [tubeCut_inner χ ht']
      apply hFlat
      have hs : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_nonneg_of_le_pi ht'.1 (by linarith [ht'.2, Real.pi_pos])
      rw [abs_of_nonneg hs, ← haS]
      exact Real.monotoneOn_sin ⟨by linarith [ht'.1, Real.pi_pos], ht'.2.le⟩
        ⟨by linarith [ha, Real.pi_pos], (hac.trans hc).le⟩ ht
  have hRight (t : ℝ) (ht : c ≤ t) : tubeCut χ t = 0 := by
    by_cases htπ : Real.pi / 2 ≤ t
    · have ht0 : ¬t < 0 := not_lt_of_ge ((ha.trans hac).le.trans ht)
      simp [tubeCut, ht0, htπ]
    · have ht' : t ∈ Ico (0 : ℝ) (Real.pi / 2) :=
        ⟨(ha.trans hac).le.trans ht, lt_of_not_ge htπ⟩
      rw [tubeCut_inner χ ht']
      apply hZero
      have hs : Real.sin c ≤ Real.sin t :=
        Real.monotoneOn_sin ⟨by linarith [ha, hac, Real.pi_pos], hc.le⟩
          ⟨by linarith [ht'.1, Real.pi_pos], ht'.2.le⟩ ht
      rw [hcS] at hs
      linarith
  refine ⟨a, c, ha, hac, hc, haS, hcS, ?_, ?_, hLeft, hRight⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro t
    by_cases ht0 : t ≤ 0
    · apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => (1 : ℝ)) t).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds (ht0.trans_lt ha)] with s hs
      exact hLeft s (le_of_lt hs)
    · by_cases htπ : Real.pi / 2 ≤ t
      · apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => (0 : ℝ)) t).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds (hc.trans_le htπ)] with s hs
        exact hRight s (le_of_lt hs)
      · have ht : t ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨lt_of_not_ge ht0, lt_of_not_ge htπ⟩
        apply (hχ.comp Real.contDiff_sin).contDiffAt.congr_of_eventuallyEq
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact tubeCut_inner χ ⟨hs.1.le, hs.2⟩
  · intro t
    unfold tubeCut
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact hRange _

run_cmd recordBoundary "SAME_SINE_CUTOFF_AND_SMOOTH_ENDPOINTS"

private abbrev S := S4StereographicMetric.S4
private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5
private abbrev Vec (p : S) := TangentSpace (𝓡 4) p

private def z4 (x : E4) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I
private def z5 (p : S) : ℂ := ((p : E5) 3 : ℂ) + ((p : E5) 4 : ℂ) * Complex.I
private def radius (x : E4) : ℝ := ‖z4 x‖
private def sincRadius (x : E4) : ℝ := Real.sinc (radius x)
private def push (N : E4 → S) (x v : E4) : Vec (N x) :=
  mfderiv 𝓘(ℝ, E4) (𝓡 4) N x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
private def dz (p : S) (v : Vec p) : ℂ :=
  mfderiv (𝓡 4) 𝓘(ℝ, ℂ) z5 p v

private def z4CLM : E4 →L[ℝ] ℂ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight (1 : ℂ)) +
    ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight Complex.I)

private theorem z4CLM_coe : (z4CLM : E4 → ℂ) = z4 := by
  funext x
  change (x 2 : ℝ) • (1 : ℂ) + (x 3 : ℝ) • Complex.I = _
  simp [z4, Complex.real_smul]

private def z5Ambient : E5 →L[ℝ] ℂ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)).smulRight (1 : ℂ)) +
    ((EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).smulRight Complex.I)

private theorem z5_smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ z5 := by
  have he : z5 = (z5Ambient : E5 → ℂ) ∘ ((↑) : S → E5) := by
    funext p
    change z5 p = ((p : E5) 3 : ℝ) • (1 : ℂ) + ((p : E5) 4 : ℝ) • Complex.I
    simp [z5, Complex.real_smul]
  rw [he]
  exact z5Ambient.contDiff.contMDiff.comp contMDiff_coe_sphere

private theorem sincRadius_smoothAt {x : E4} (hx : z4 x ≠ 0) :
    ContDiffAt ℝ ∞ sincRadius x := by
  have hZ : ContDiff ℝ ∞ z4 := z4CLM_coe ▸ z4CLM.contDiff
  have hR : ContDiffAt ℝ ∞ radius x :=
    (contDiffAt_norm ℝ hx).comp x hZ.contDiffAt
  have hRne : radius x ≠ 0 := norm_ne_zero_iff.mpr hx
  have he : sincRadius =ᶠ[𝓝 x] (fun y => Real.sin (radius y) / radius y) := by
    filter_upwards [(isOpen_ne_fun hZ.continuous continuous_const).mem_nhds hx] with y hy
    exact Real.sinc_of_ne_zero (norm_ne_zero_iff.mpr hy)
  exact ((Real.contDiff_sin.contDiffAt.comp x hR).div hR hRne).congr_of_eventuallyEq he

private theorem chart_derivative (N : E4 → S) (hN : ContMDiff 𝓘(ℝ, E4) (𝓡 4) ∞ N)
    (x v : E4) : dz (N x) (push N x v) = fderiv ℝ (z5 ∘ N) x v := by
  let w : TangentSpace 𝓘(ℝ, E4) x := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v
  have hChain : (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, ℂ) (z5 ∘ N) x w : ℂ) =
      dz (N x) (push N x v) :=
    mfderiv_comp_apply x (z5_smooth.contMDiffAt.mdifferentiableAt (by simp))
      (hN.contMDiffAt.mdifferentiableAt (by simp)) w
  rw [← hChain, mfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    w, ContinuousLinearEquiv.apply_symm_apply]
  rfl

private theorem scaled_im (k l : ℝ) (z w : ℂ) :
    (star ((k : ℂ) * z) * ((k : ℂ) * w + (l : ℂ) * z)).im =
      k ^ 2 * (star z * w).im := by
  simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re,
    Complex.conj_im, Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, sub_zero]
  ring

private theorem angular_coordinates (x v : E4) :
    (star (z4 x) * z4 v).im / ‖z4 x‖ ^ 2 =
      ((-x 3) * v 2 + x 2 * v 3) / (x 2 ^ 2 + x 3 ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [z4, Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.add_im,
    Complex.add_re, Complex.conj_im, Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, sub_zero, mul_one]
  ring

private theorem chart_angular (N : E4 → S) (U : Set E4)
    (hN : ContMDiff 𝓘(ℝ, E4) (𝓡 4) ∞ N) (hU : IsOpen U)
    (hTube : ∀ x ∈ U, z4 x ≠ 0 ∧ radius x < Real.pi / 2 ∧
      z5 (N x) = (sincRadius x : ℂ) * z4 x)
    (x : E4) (hx : x ∈ U) :
    ‖z5 (N x)‖ = Real.sin (radius x) ∧ z5 (N x) ≠ 0 ∧
      ∀ v : E4, (star (z5 (N x)) * dz (N x) (push N x v)).im / ‖z5 (N x)‖^2 =
        ((-x 3) * v 2 + x 2 * v 3) / (x 2^2 + x 3^2) := by
  obtain ⟨hz, hrπ, hfac⟩ := hTube x hx
  have hr : 0 < radius x := norm_pos_iff.mpr hz
  have hs : 0 < Real.sin (radius x) :=
    Real.sin_pos_of_pos_of_lt_pi hr (by linarith [Real.pi_pos])
  have hk : 0 < sincRadius x := by
    change 0 < Real.sinc (radius x)
    rw [Real.sinc_of_ne_zero hr.ne']
    exact div_pos hs hr
  have hNorm : ‖z5 (N x)‖ = sincRadius x * radius x := by
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
    rfl
  have hNormSin : ‖z5 (N x)‖ = Real.sin (radius x) := by
    rw [hNorm, sincRadius, Real.sinc_of_ne_zero hr.ne', div_mul_cancel₀ _ hr.ne']
  have hNz : z5 (N x) ≠ 0 := norm_pos_iff.mp (hNormSin.symm ▸ hs)
  refine ⟨hNormSin, hNz, ?_⟩
  intro v
  have hz4 : HasFDerivAt z4 z4CLM x := z4CLM_coe ▸ z4CLM.hasFDerivAt
  have hκ := (sincRadius_smoothAt hz).differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hScale : HasFDerivAt (fun y => (sincRadius y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ sincRadius x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hκ.hasFDerivAt
  have hd := DFunLike.congr_fun (hScale.mul' hz4).fderiv v
  change fderiv ℝ (fun y => (sincRadius y : ℂ) * z4 y) x v =
    (sincRadius x : ℂ) * z4CLM v + ((fderiv ℝ sincRadius x v : ℝ) : ℂ) * z4 x at hd
  have he : (z5 ∘ N) =ᶠ[𝓝 x] (fun y => (sincRadius y : ℂ) * z4 y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hTube y hy).2.2
  have hD : dz (N x) (push N x v) =
      (sincRadius x : ℂ) * z4 v + ((fderiv ℝ sincRadius x v : ℝ) : ℂ) * z4 x := by
    rw [chart_derivative N hN, he.fderiv_eq, hd, congrFun z4CLM_coe v]
  calc
    (star (z5 (N x)) * dz (N x) (push N x v)).im / ‖z5 (N x)‖^2 =
        (sincRadius x)^2 * (star (z4 x) * z4 v).im / (sincRadius x * radius x)^2 := by
      rw [hNorm, hD, hfac, scaled_im]
    _ = (star (z4 x) * z4 v).im / ‖z4 x‖ ^ 2 := by
      change _ = (star (z4 x) * z4 v).im / (radius x)^2
      field_simp [hk.ne', hr.ne']
    _ = ((-x 3) * v 2 + x 2 * v 3) / (x 2^2 + x 3^2) := angular_coordinates x v

run_cmd recordBoundary "ACTUAL_MANIFOLD_TANGENT_CHAIN_AND_SINC_CANCELLATION"

theorem the_original_angular_form_keeps_its_exact_tube_cutoff :
let S := S4StereographicMetric.S4;
let E4 := S4StereographicMetric.E4;
let E5 := S4StereographicMetric.E5;
let Vec := fun p : S => TangentSpace (𝓡 4) p;
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let z5 := fun p : S => ((p : E5) 3 : ℂ) + ((p : E5) 4 : ℂ) * Complex.I;
let r := fun x : E4 => ‖z4 x‖;
let dz := fun (p : S) (v : Vec p) => (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) z5 p v);
let push := fun (N : E4 → S) (x v : E4) =>
  mfderiv 𝓘(ℝ,E4) (𝓡 4) N x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
∀ (ε : ℝ) (χ : ℝ → ℝ), 0 < ε → ε < 1 →
  ContDiff ℝ ∞ χ → (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) →
  (∀ t : ℝ, |t| ≤ ε / 4 → χ t = 1) → tsupport χ ⊆ Set.Icc (-ε / 2) (ε / 2) →
  ∃ (a c : ℝ) (cut : ℝ → ℝ),
    0 < a ∧ a < c ∧ c < Real.pi / 2 ∧
    Real.sin a = ε / 4 ∧ Real.sin c = 3 * ε / 4 ∧
    ContDiff ℝ ∞ cut ∧ (∀ t, 0 ≤ cut t ∧ cut t ≤ 1) ∧
    (∀ t ≤ a, cut t = 1) ∧ (∀ t ≥ c, cut t = 0) ∧
    (∀ t ∈ Set.Ico (0 : ℝ) (Real.pi / 2), cut t = χ (Real.sin t)) ∧
    ∀ (N : E4 → S) (U : Set E4) (η : (p : S) → Vec p →L[ℝ] ℝ),
      ContMDiff 𝓘(ℝ,E4) (𝓡 4) ∞ N → IsOpen U →
      (∀ x ∈ U, z4 x ≠ 0 ∧ r x < Real.pi / 2 ∧
        z5 (N x) = (Real.sinc (r x) : ℂ) * z4 x) →
      (∀ p : S, z5 p ≠ 0 → ∀ v : Vec p,
        η p v = χ ‖z5 p‖ * ((star (z5 p) * dz p v).im / ‖z5 p‖^2)) →
      ∀ x ∈ U, ‖z5 (N x)‖ = Real.sin (r x) ∧ ∀ v : E4,
        η (N x) (push N x v) =
          cut (r x) * (((-x 3) * v 2 + x 2 * v 3) / (x 2^2 + x 3^2))
:= by
  intro _ _ _ _ _ _ _ _ _ ε χ hε hε₁ hχ hRange hFlat hSupp
  obtain ⟨a, c, ha, hac, hc, haS, hcS, hcut, hcutRange, hLeft, hRight⟩ :=
    tubeCut_properties ε χ hε hε₁ hχ hRange hFlat hSupp
  refine ⟨a, c, tubeCut χ, ha, hac, hc, haS, hcS, hcut, hcutRange, hLeft, hRight,
    (fun _ ht => tubeCut_inner χ ht), ?_⟩
  intro N U η hN hU hTube hη x hx
  obtain ⟨hr, hNz, hAngle⟩ := chart_angular N U hN hU hTube x hx
  refine ⟨hr, ?_⟩
  intro v
  change η (N x) (push N x v) = tubeCut χ (radius x) *
    (((-x 3) * v 2 + x 2 * v 3) / (x 2^2 + x 3^2))
  have hEta : η (N x) (push N x v) =
      χ ‖z5 (N x)‖ * ((star (z5 (N x)) * dz (N x) (push N x v)).im / ‖z5 (N x)‖^2) :=
    hη (N x) hNz (push N x v)
  have hrπ : radius x < Real.pi / 2 := (hTube x hx).2.1
  have hCutX : tubeCut χ (radius x) = χ (Real.sin (radius x)) :=
    tubeCut_inner χ (t := radius x) ⟨norm_nonneg _, hrπ⟩
  rw [hEta, hAngle v, hr, hCutX]

run_cmd recordBoundary "EXACT_ORIGINAL_CUTOFF_AND_ANGULAR_ONEFORM_READOUT"
end KnotHolonomy.ProofExecution20261113.OriginalAngularFormKeepsItsExactTubeCutoff

run_cmd do
  let out ← IO.getStderr
  out.putStrLn "B903:SOURCE_EOF:NOT_PASS"
  out.flush
