import KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsActualSmoothRadialGreenFormula
import KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
import KnotHolonomy.ProofExecution20261113.OriginalExactChernSimonsFluxHasItsActualGlobalClosedShell
import KnotHolonomy.ProofExecution20261113.OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod

noncomputable section
open Set Filter Function Metric MeasureTheory Matrix Manifold CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SphereIntegration
  (E4 sphereSurfaceMeasure sphereSurfaceMeasure_eq_toSphere)
open OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod
open OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod
open OriginalSameAnnularCurvatureControlsItsActualChernSimonsJumps
open OriginalUnitBallHasItsActualSmoothRadialGreenFormula
open OriginalFourDimensionalChernSimonsDifferential
open OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree (gaugeRead)
open scoped ContDiff ENNReal NNReal BigOperators Manifold Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalLogAnnulusHasItsActualSignedChernSimonsStokes

open private affine_pull_integral affine_hasFDerivAt from
  KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
open private existsRadialCutoff extendByCutoff from
  KnotHolonomy.ProofExecution20261113.OriginalExactChernSimonsFluxHasItsActualGlobalClosedShell
open private adjacent_sphere_raw_annulus_bound signed_six_curvature_entries_bound from
  KnotHolonomy.ProofExecution20261113.OriginalSameAnnularCurvatureControlsItsActualChernSimonsJumps
open private sameQuaternionFrame_positive sameQuaternionFrame_continuous from
  KnotHolonomy.ProofExecution20261113.OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod
open private period_constant_and_endpoint_gap from
  KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsBoundTheirActualPeriodicAnnulusEnergy

/-- Actual positive homothety takes the unit open ball to the physical open ball. -/
private theorem physical_ball_image (c : E4) (r : ℝ) (hr : 0 < r) :
    (fun x : E4 => c + r • x) '' ball (0 : E4) 1 = ball c r := by
  have hscale (x : E4) : ‖(c + r • x) - c‖ = r * ‖x‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ball, dist_eq_norm, sub_zero] at hx
    rw [mem_ball, dist_eq_norm, hscale]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hx hr
  · intro hy
    let x : E4 := r⁻¹ • (y - c)
    have h : c + r • x = y := by
      dsimp [x]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      abel
    refine ⟨x, ?_, h⟩
    rw [mem_ball, dist_eq_norm, sub_zero]
    have hdist : ‖(c + r • x) - c‖ < r := by
      rw [h]
      rw [← dist_eq_norm]
      exact mem_ball.mp hy
    have hh : r * ‖x‖ < r * 1 := by simpa only [hscale, mul_one] using hdist
    exact (mul_lt_mul_iff_of_pos_left hr).mp hh

private theorem exact_native_measure_boundary_transport (H : S3 → ℝ) :
    (∫ p : S3, H p ∂(volume : Measure E4).toSphere) =
      ∫ p : S3, H p ∂sphereSurfaceMeasure :=
  congrArg (fun μ : Measure S3 => ∫ p : S3, H p ∂μ) sphereSurfaceMeasure_eq_toSphere.symm

/-- The original Green lemma, at the actual physical radius and with true native sigma. -/
private theorem physical_scalar_Green (c : E4) {r : ℝ} (hr : 0 < r)
    (F : E4 → ℝ) (hF : ContDiff ℝ ∞ F) (i : Fin 4) :
    (∫ x in ball c r, fderiv ℝ F x (basis4 i)) =
      ∫ p : S3, r ^ 3 * (p : E4) i * F (c + r • (p : E4)) ∂sphereSurfaceMeasure := by
  let T : E4 → E4 := fun x => c + r • x
  let D : E4 → ℝ := fun x => fderiv ℝ F x (basis4 i)
  have hT : ContDiff ℝ ∞ T := contDiff_const.add (contDiff_id.const_smul r)
  have hFT : ContDiff ℝ 1 (F ∘ T) := (hF.comp hT).of_le (by simp)
  have hchain (x : E4) : fderiv ℝ (F ∘ T) x (basis4 i) = r * D (T x) := by
    rw [((hF.differentiable (by simp) (T x)).hasFDerivAt.comp x
      (affine_hasFDerivAt c x r)).fderiv]
    simp [D]
  have hunit := ((the_same_original_unit_ball_has_its_actual_smooth_radial_green_formula ℝ).2
    (F ∘ T) hFT i).2
  change (∫ x in ball (0 : E4) 1, fderiv ℝ (F ∘ T) x (basis4 i)) =
    ∫ p : S3, (p : E4) i • F (T (p : E4)) ∂(volume : Measure E4).toSphere at hunit
  have hgreen := hunit.trans (exact_native_measure_boundary_transport
    (fun p : S3 => (p : E4) i • F (T (p : E4))))
  simp_rw [hchain, integral_const_mul, smul_eq_mul] at hgreen
  have hpull := affine_pull_integral c r hr (ball (0 : E4) 1) D
  change (∫ x in ball (0 : E4) 1, D (T x)) =
    (r ^ 4)⁻¹ • ∫ x in T '' ball (0 : E4) 1, D x at hpull
  rw [show T '' ball (0 : E4) 1 = ball c r from physical_ball_image c r hr,
      smul_eq_mul] at hpull
  rw [hpull] at hgreen
  change (∫ x in ball c r, D x) =
    ∫ p : S3, r ^ 3 * (p : E4) i * F (T (p : E4)) ∂sphereSurfaceMeasure
  simp_rw [mul_assoc, integral_const_mul]
  rw [← hgreen]
  field_simp

private theorem compact_ball_derivative_integrable {G : E4 → ℝ} (hG : ContDiff ℝ ∞ G)
    (c : E4) (r : ℝ) (i : Fin 4) :
    IntegrableOn (fun x => fderiv ℝ G x (basis4 i)) (ball c r) := by
  have h : Continuous (fun x => fderiv ℝ G x (basis4 i)) :=
    (hG.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  exact (h.continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set
    ball_subset_closedBall

private def physicalBand (c : E4) (r s : ℝ) : Set E4 :=
  {x | ‖x - c‖ ∈ Ioo r s}

private theorem physicalBand_measurable (c : E4) (r s : ℝ) :
    MeasurableSet (physicalBand c r s) :=
  measurableSet_Ioo.preimage (continuous_id.sub continuous_const).norm.measurable

private theorem ball_subtraction_ae (c : E4) (r s : ℝ) :
    ball c s \ ball c r =ᵐ[volume] physicalBand c r s := by
  have hzero : (volume : Measure E4) (sphere c r) = 0 :=
    Measure.addHaar_sphere volume c r
  have hne : ∀ᵐ x ∂(volume : Measure E4), x ∉ sphere c r := by
    apply ae_iff.mpr
    rw [show {x : E4 | ¬ x ∉ sphere c r} = sphere c r from by
      ext x
      simp only [Set.mem_ofPred_eq, not_not]]
    exact hzero
  filter_upwards [hne] with x hx
  apply propext
  change (dist x c < s ∧ ¬dist x c < r) ↔ (r < ‖x - c‖ ∧ ‖x - c‖ < s)
  have he : ‖x - c‖ ≠ r := by
    intro he
    exact hx (mem_sphere.2 (by rwa [dist_eq_norm]))
  rw [dist_eq_norm, not_lt]
  exact ⟨fun h => ⟨lt_of_le_of_ne h.2 he.symm,h.1⟩,fun h => ⟨h.2,h.1.le⟩⟩

/-- Subtract the two true ball integrals; only the lower spherical seam is volume-null. -/
private theorem band_scalar_Green (c : E4) {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (F : E4 → ℝ) (hF : ContDiff ℝ ∞ F) (i : Fin 4) :
    (∫ p : S3, s ^ 3 * (p : E4) i * F (c + s • (p : E4)) ∂sphereSurfaceMeasure) -
    (∫ p : S3, r ^ 3 * (p : E4) i * F (c + r • (p : E4)) ∂sphereSurfaceMeasure) =
      ∫ x in physicalBand c r s, fderiv ℝ F x (basis4 i) := by
  rw [← physical_scalar_Green c (hr.trans hrs) F hF i,
      ← physical_scalar_Green c hr F hF i,
      ← setIntegral_congr_set (ball_subtraction_ae c r s)]
  exact (setIntegral_sdiff measurableSet_ball
    (compact_ball_derivative_integrable hF c s i)
    (ball_subset_ball hrs.le)).symm

private theorem matrix_mul_smooth {O : Set E4} {M N : E4 → Matrix2}
    (hM : ContDiffOn ℝ ∞ M O) (hN : ContDiffOn ℝ ∞ N O) :
    ContDiffOn ℝ ∞ (fun x => M x * N x) O := by
  apply contDiffOn_pi.2
  intro i
  apply contDiffOn_pi.2
  intro j
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum (fun k _ =>
    ((contDiffOn_pi.mp (contDiffOn_pi.mp hM i)) k).mul
      ((contDiffOn_pi.mp (contDiffOn_pi.mp hN k)) j))

private theorem ambient_cs_smooth {O : Set E4} (hO : IsOpen O)
    {A : Fin 4 → E4 → Matrix2} (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O)
    (i j k : Fin 4) : ContDiffOn ℝ ∞ (ambientConnCS A i j k) O := by
  have hD (a b : Fin 4) :
      ContDiffOn ℝ ∞ (fun x => fderiv ℝ (A b) x (basis4 a)) O :=
    ((hA b).fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hE (a b : Fin 4) : ContDiffOn ℝ ∞ (ambientConnExterior A a b) O :=
    (hD a b).sub (hD b a)
  have hProd (a b : Fin 4) := matrix_mul_smooth (hA a) (hA b)
  have hTriple (a b c : Fin 4) := matrix_mul_smooth (hProd a b) (hA c)
  have hCube : ContDiffOn ℝ ∞ (ambientConnCube A i j k) O :=
    (((((hTriple i j k).add (hTriple j k i)).add (hTriple k i j)).sub
      (hTriple i k j)).sub (hTriple k j i)).sub (hTriple j i k)
  have hThird : ContDiffOn ℝ ∞ (fun x => (2 / 3 : ℂ) • ambientConnCube A i j k x) O :=
    hCube.const_smul (2 / 3 : ℂ)
  have hM : ContDiffOn ℝ ∞
      (fun x => A i x * ambientConnExterior A j k x + A j x * ambientConnExterior A k i x +
        A k x * ambientConnExterior A i j x + (2 / 3 : ℂ) • ambientConnCube A i j k x) O :=
    (((matrix_mul_smooth (hA i) (hE j k)).add
      (matrix_mul_smooth (hA j) (hE k i))).add
      (matrix_mul_smooth (hA k) (hE i j))).add hThird
  unfold ambientConnCS Matrix.trace
  exact ContDiffOn.sum fun l _ => (contDiffOn_pi.mp (contDiffOn_pi.mp hM l)) l

private def signedFlux (A : Fin 4 → E4 → Matrix2) (i : Fin 4) (x : E4) : ℂ :=
  (![ambientConnCS A 1 2 3 x, -ambientConnCS A 0 2 3 x,
      ambientConnCS A 0 1 3 x, -ambientConnCS A 0 1 2 x] : Fin 4 → ℂ) i

private theorem signedFlux_smooth {O : Set E4} (hO : IsOpen O)
    {A : Fin 4 → E4 → Matrix2} (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O)
    (i : Fin 4) : ContDiffOn ℝ ∞ (signedFlux A i) O := by
  fin_cases i
  · exact ambient_cs_smooth hO hA 1 2 3
  · exact (ambient_cs_smooth hO hA 0 2 3).neg
  · exact ambient_cs_smooth hO hA 0 1 3
  · exact (ambient_cs_smooth hO hA 0 1 2).neg

private def csDenom : ℝ := 8 * Real.pi ^ 2

private theorem signed_flux_divergence_eq (A : Fin 4 → E4 → Matrix2) (x : E4) :
    (∑ i : Fin 4, (fderiv ℝ (signedFlux A i) x (basis4 i)).re) / csDenom =
      sameStokesIntegrand A x := by
  have h0 : signedFlux A 0 = ambientConnCS A 1 2 3 := rfl
  have h1 : signedFlux A 1 = -ambientConnCS A 0 2 3 := rfl
  have h2 : signedFlux A 2 = ambientConnCS A 0 1 3 := rfl
  have h3 : signedFlux A 3 = -ambientConnCS A 0 1 2 := rfl
  simp only [Fin.sum_univ_four, h0, h1, h2, h3, sameStokesIntegrand, fderiv_neg,
    _root_.neg_apply, csDenom, sub_eq_add_neg, Complex.add_re, Complex.neg_re]

private theorem physical_sphere_norm (c : E4) {r : ℝ} (hr : 0 < r) (p : S3) :
    ‖(c + r • (p : E4)) - c‖ = r := by
  have hp : ‖(p : E4)‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  rw [add_sub_cancel_left, norm_smul, hp, Real.norm_eq_abs, abs_of_pos hr, mul_one]

private theorem actual_signed_band_stokes
    (c : E4) (O : Set E4) (A : Fin 4 → E4 → Matrix2) {lo r s hi : ℝ}
    (hlo : 0 ≤ lo) (hlr : lo < r) (hrs : r < s) (hsh : s < hi)
    (hO : IsOpen O) (ha : ∀ i, ContDiffOn ℝ ∞ (A i) O) (hOann : physicalBand c lo hi ⊆ O) :
    IntegrableOn (sameStokesIntegrand A) (physicalBand c r s) ∧
    ambientConnNativeRead c s A - ambientConnNativeRead c r A =
      ∫ x in physicalBand c r s, sameStokesIntegrand A x := by
  let a := (lo + r) / 2
  let b := (s + hi) / 2
  have hla : lo < a := by dsimp [a]; linarith
  have har : a < r := by dsimp [a]; linarith
  have hsb : s < b := by dsimp [b]; linarith
  have hbh : b < hi := by dsimp [b]; linarith
  have hWide : IsOpen (physicalBand c a b) :=
    isOpen_Ioo.preimage (continuous_id.sub continuous_const).norm
  have hwO : physicalBand c a b ⊆ O :=
    fun x hx => hOann ⟨hla.trans hx.1,hx.2.trans hbh⟩
  have hmid : physicalBand c r s ⊆ physicalBand c a b :=
    fun _ h => ⟨har.trans h.1,h.2.trans hsb⟩
  obtain ⟨χ, hχ, hc, hs, _, hone⟩ :=
    existsRadialCutoff c hlo hla (har.trans (hrs.trans hsb)) hbh
  let w : Fin 4 → E4 → ℝ := fun i x => (χ x • signedFlux A i x).re
  have hw (i : Fin 4) : ContDiff ℝ ∞ (w i) :=
    Complex.reCLM.contDiff.comp
      (extendByCutoff hχ hc (hs.trans hOann) hO (signedFlux_smooth hO ha i)).1
  have hwe (i : Fin 4) (x : E4) (hx : x ∈ physicalBand c a b) :
      w i x = (signedFlux A i x).re := by
    simp only [w, hone x hx, one_smul]
  let D : E4 → ℝ := fun x => (∑ i, fderiv ℝ (w i) x (basis4 i)) / csDenom
  have hDeq (x : E4) (hx : x ∈ physicalBand c a b) :
      D x = sameStokesIntegrand A x := by
    rw [← signed_flux_divergence_eq]
    unfold D
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have he : w i =ᶠ[𝓝 x] Complex.re ∘ signedFlux A i := by
      filter_upwards [hWide.mem_nhds hx] with y hy
      exact hwe i y hy
    have hd := (((signedFlux_smooth hO ha i) x (hwO hx)).contDiffAt
      (hO.mem_nhds (hwO hx))).differentiableAt (by simp)
    have hRe := (Complex.reCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    rw [he.fderiv_eq]
    change fderiv ℝ (Complex.reCLM ∘ signedFlux A i) x (basis4 i) = _
    rw [hRe]
    rfl
  have haball : physicalBand c r s ⊆ ball c s :=
    fun _ hx => mem_ball.2 ((dist_eq_norm _ _).trans_lt hx.2)
  have hcont (i : Fin 4) : Continuous (fun x => fderiv ℝ (w i) x (basis4 i)) :=
    ((hw i).fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  have hDcont : Continuous D := (continuous_finsetSum _ fun i _ => hcont i).div_const _
  have hDint : IntegrableOn D (physicalBand c r s) :=
    (hDcont.continuousOn.integrableOn_compact (isCompact_closedBall c s)).mono_set
      (haball.trans ball_subset_closedBall)
  have hde : D =ᵐ[(volume : Measure E4).restrict (physicalBand c r s)] sameStokesIntegrand A :=
    (ae_restrict_iff' (physicalBand_measurable c r s)).2
      (ae_of_all _ fun x hx => hDeq x (hmid hx))
  refine ⟨hDint.congr hde, ?_⟩
  let Q (ρ : ℝ) (i : Fin 4) (p : S3) : ℝ := ρ ^ 3 * (p : E4) i * w i (c + ρ • (p : E4))
  have hQ (ρ : ℝ) (i : Fin 4) : Integrable (Q ρ i) sphereSurfaceMeasure := by
    have hco : Continuous (fun p : S3 => (p : E4) i) :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    have hp : Continuous (fun p : S3 => c + ρ • (p : E4)) :=
      continuous_const.add (continuous_subtype_val.const_smul ρ)
    have hcon : Continuous (Q ρ i) :=
      (continuous_const.mul hco).mul ((hw i).continuous.comp hp)
    exact hcon.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hread {ρ : ℝ} (hρ : 0 < ρ) (hρa : a < ρ) (hρb : ρ < b) :
      ambientConnNativeRead c ρ A =
        (∑ i : Fin 4, ∫ p, Q ρ i p ∂sphereSurfaceMeasure) / csDenom := by
    rw [← integral_finsetSum Finset.univ (fun i _ => hQ ρ i)]
    simp only [← integral_div]
    apply integral_congr_ae
    filter_upwards with p
    have hp : c + ρ • (p : E4) ∈ physicalBand c a b := by
      change ‖(c + ρ • (p : E4)) - c‖ ∈ Ioo a b
      rw [physical_sphere_norm c hρ]
      exact ⟨hρa,hρb⟩
    change ρ ^ 3 * (∑ i : Fin 4, (p : E4) i * (signedFlux A i (c + ρ • (p : E4))).re) /
      csDenom = (∑ i : Fin 4, Q ρ i p) / csDenom
    congr 1
    simp only [Q, hwe _ _ hp, Finset.mul_sum, mul_assoc]
  have hri : 0 < r := hlo.trans_lt hlr
  rw [hread (hri.trans hrs) (har.trans hrs) hsb, hread hri har (hrs.trans hsb),
    ← sub_div, ← Finset.sum_sub_distrib]
  have hb (i : Fin 4) : (∫ p, Q s i p ∂sphereSurfaceMeasure) -
      (∫ p, Q r i p ∂sphereSurfaceMeasure) =
        ∫ x in physicalBand c r s, fderiv ℝ (w i) x (basis4 i) :=
    band_scalar_Green c hri hrs (w i) (hw i) i
  simp_rw [hb]
  rw [← integral_finsetSum Finset.univ
        (fun i _ => (compact_ball_derivative_integrable (hw i) c s i).mono_set haball),
      ← integral_div]
  exact integral_congr_ae hde

/-- The original collar hypotheses, omitting exactly the old supplied Stokes field.
No regularity at the two exterior endpoints is asserted. -/
structure OriginalOpenSmoothLogCollarInput (c : E4) (O : Set E4) (A : Fin 4 → E4 → Matrix2)
    (raw : E4 → ℝ) (a C η : ℝ) (L : ℕ) (t : Fin (L + 1) → ℝ) : Prop where
  openDomain : IsOpen O
  smoothA : ∀ i, ContDiffOn ℝ ∞ (A i) O
  contained : sameLogAnnulus c a (a + ((L + 1 : ℕ) : ℝ)) ⊆ O
  measurable : Measurable raw
  nonnegRaw : ∀ x, 0 ≤ raw x
  integrableRaw : IntegrableOn raw (sameLogAnnulus c a (a + ((L + 1 : ℕ) : ℝ)))
  nonnegC : 0 ≤ C
  nonnegEta : 0 ≤ η
  curvature : ∀ x ∈ sameLogAnnulus c a (a + ((L + 1 : ℕ) : ℝ)), sameCurvatureSquare A x ≤ C * raw x
  masses : ∀ j : Fin (L + 1), (∫ x in sameLogAnnulus c (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1), raw x) ≤ η
  cells : ∀ j, t j ∈ Ioo (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1)

def ActualInteriorLogStokes : Prop :=
  ∀ (c : E4) (O : Set E4) (A : Fin 4 → E4 → Matrix2) (a b l u : ℝ),
    IsOpen O → (∀ i, ContDiffOn ℝ ∞ (A i) O) → sameLogAnnulus c a b ⊆ O →
    a < l → l < u → u < b →
    IntegrableOn (sameStokesIntegrand A) (sameLogAnnulus c l u) ∧
      sameLogRead c A u - sameLogRead c A l =
        ∫ x in sameLogAnnulus c l u, sameStokesIntegrand A x

theorem the_same_log_annulus_between_actual_interior_spheres_has_its_signed_stokes :
    ActualInteriorLogStokes := by
  intro c O A a b l u hO hA hSub hal hlu hub
  exact actual_signed_band_stokes c O A (Real.exp_pos a).le
    (Real.exp_lt_exp.mpr hal) (Real.exp_lt_exp.mpr hlu) (Real.exp_lt_exp.mpr hub) hO hA hSub

private theorem actual_curvature_dominates_dcs {c : E4} {O : Set E4}
    {A : Fin 4 → E4 → Matrix2} {raw : E4 → ℝ} {a C η : ℝ} {L : ℕ} {t : Fin (L + 1) → ℝ}
    (collar : OriginalOpenSmoothLogCollarInput c O A raw a C η L t) :
    ∀ x ∈ sameLogAnnulus c a (a + ((L + 1 : ℕ) : ℝ)),
      ‖sameStokesIntegrand A x‖ ≤ (C / (8 * Real.pi ^ 2)) * raw x := by
  intro x hx
  have hD := (the_original_chern_simons_differential_is_the_curvature_square
    O A collar.openDomain collar.smoothA).2 x (collar.contained hx)
  have hW := signed_six_curvature_entries_bound (fun i j => sameCurvature A i j x)
  rw [Real.norm_eq_abs, sameStokesIntegrand, abs_div, abs_of_nonneg (by positivity : 0 ≤ 8 * Real.pi ^ 2)]
  change |(fderiv ℝ (ambientConnCS A 1 2 3) x (basis4 0) -
      fderiv ℝ (ambientConnCS A 0 2 3) x (basis4 1) +
      fderiv ℝ (ambientConnCS A 0 1 3) x (basis4 2) -
      fderiv ℝ (ambientConnCS A 0 1 2) x (basis4 3)).re| / (8 * Real.pi ^ 2) ≤ _
  change (fderiv ℝ (ambientConnCS A 1 2 3) x (basis4 0) -
      fderiv ℝ (ambientConnCS A 0 2 3) x (basis4 1) +
      fderiv ℝ (ambientConnCS A 0 1 3) x (basis4 2) -
      fderiv ℝ (ambientConnCS A 0 1 2) x (basis4 3)) =
    (2 : ℂ) * Matrix.trace (sameCurvature A 0 1 x * sameCurvature A 2 3 x -
      sameCurvature A 0 2 x * sameCurvature A 1 3 x +
      sameCurvature A 0 3 x * sameCurvature A 1 2 x) at hD
  rw [hD]
  calc
    _ ≤ (C * raw x) / (8 * Real.pi ^ 2) :=
      div_le_div_of_nonneg_right (hW.trans (collar.curvature x hx)) (by positivity)
    _ = _ := by ring

private theorem adjacent_actual_period_bound
    {c : E4} {O : Set E4} {A : Fin 4 → E4 → Matrix2} {raw : E4 → ℝ} {a C η : ℝ}
    {L : ℕ} {t : Fin (L + 1) → ℝ}
    (collar : OriginalOpenSmoothLogCollarInput c O A raw a C η L t)
    (i j : Fin (L + 1)) (hNext : j.val = i.val + 1) :
    |sameLogRead c A (t j) - sameLogRead c A (t i)| ≤ (C / (8 * Real.pi ^ 2)) * (2 * η) := by
  obtain ⟨hti, htj, hij, hEnergy⟩ :=
    adjacent_sphere_raw_annulus_bound c raw a η (L + 1)
      collar.measurable collar.nonnegRaw collar.integrableRaw collar.nonnegEta collar.masses t collar.cells i j hNext
  have hlo : a < t i := calc
    a ≤ a + (i.val : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    _ < t i := (collar.cells i).1
  have hhi : t j < a + ((L + 1 : ℕ) : ℝ) := calc
    t j < a + (j.val : ℝ) + 1 := (collar.cells j).2
    _ ≤ a + ((L + 1 : ℕ) : ℝ) := by
      have h : ((j.val + 1 : ℕ) : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
      rw [Nat.cast_add, Nat.cast_one] at h
      linarith
  obtain ⟨hLocal, hRead⟩ := the_same_log_annulus_between_actual_interior_spheres_has_its_signed_stokes
    c O A a (a + ((L + 1 : ℕ) : ℝ)) (t i) (t j) collar.openDomain collar.smoothA collar.contained hlo hij hhi
  let shell := sameLogAnnulus c (t i) (t j)
  have hSub : shell ⊆ sameLogAnnulus c a (a + ((L + 1 : ℕ) : ℝ)) := fun _ hx =>
    ⟨(Real.exp_lt_exp.mpr hlo).trans hx.1,hx.2.trans (Real.exp_lt_exp.mpr hhi)⟩
  have hRawLocal : IntegrableOn raw shell := collar.integrableRaw.mono_set hSub
  let scale : ℝ := C / (8 * Real.pi ^ 2)
  calc
    _ = ‖∫ x in shell, sameStokesIntegrand A x‖ := by rw [Real.norm_eq_abs, hRead]
    _ ≤ ∫ x in shell, ‖sameStokesIntegrand A x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in shell, scale * raw x :=
      setIntegral_mono_on hLocal.norm (hRawLocal.const_mul scale)
        (physicalBand_measurable c (Real.exp (t i)) (Real.exp (t j)))
        (fun x hx => actual_curvature_dominates_dcs collar x (hSub hx))
    _ = scale * (∫ x in shell, raw x) := integral_const_mul scale raw
    _ ≤ _ := mul_le_mul_of_nonneg_left hEnergy (div_nonneg collar.nonnegC (by positivity))

def ActualOpenCollarIntegerConclusion : Prop :=
  ∀ (c : E4) (O : Set E4) (A : Fin 4 → E4 → Matrix2) (raw : E4 → ℝ)
    (a C K η : ℝ) (L : ℕ) (t : Fin (L + 1) → ℝ)
    (D : Fin (L + 1) → Set E4) (g h : Fin (L + 1) → E4 → Matrix2)
    (U V : Fin (L + 1) → S3 → ℝ),
    OriginalOpenSmoothLogCollarInput c O A raw a C η L t →
    (∀ j, SameSphereGaugeInput c (Real.exp (t j)) O (D j) A (g j) (h j) (U j) (V j) K η) →
    0 ≤ K → η ≤ 1 → (2 * coulombPeriodConstant K + collarJumpConstant C) * η < 1 →
    ExactSameNeckDegreeConclusion c A t g h K C η

theorem the_same_smooth_log_neck_reads_its_integer_without_a_stokes_premise :
    ActualOpenCollarIntegerConclusion := by
  intro c O A raw a C K η L t D g h U V collar sphere hK hη hsmall
  let cs : Fin (L + 1) → ℝ := fun j => sameLogRead c A (t j)
  have hstep (j : Fin L) : |cs j.succ - cs j.castSucc| ≤ collarJumpConstant C * η := by
    calc
      _ ≤ (C / (8 * Real.pi ^ 2)) * (2 * η) := adjacent_actual_period_bound collar j.castSucc j.succ rfl
      _ = _ := by simp only [collarJumpConstant, mul_assoc]
  have hloc (j : Fin (L + 1)) :
      ∃ n : ℤ,
        (∃ (f : S3 → S3) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f),
          (∀ p : S3, gaugeRead c (Real.exp (t j)) (g j) p = (f p : E4)) ∧
          integralSingularHomologyMap 3 (⟨f, hf.continuous⟩ : ContinuousMap S3 S3) =
            n • (LinearMap.id : integralSingularHomology 3 S3 →ₗ[ℤ] integralSingularHomology 3 S3) ∧
          sameLogRead c (gaugeAmbient A (g j) (h j)) (t j) - cs j = -(n : ℝ)) ∧
        |cs j - (n : ℝ)| ≤ coulombPeriodConstant K * η := by
    have he : Real.sqrt η ≤ 1 := (Real.sqrt_le_sqrt hη).trans_eq Real.sqrt_one
    let s := sphere j
    obtain ⟨f, hf, n, hread, hdegree, hsign, hsize⟩ :=
      the_same_smooth_gauge_degree_feeds_its_actual_intrinsic_coulomb_read_bound
        sameQuaternionFrame sameQuaternionFrame_positive sameQuaternionFrame_continuous
        c (Real.exp (t j)) (D j) A (g j) (h j) (Real.exp_pos _) s.openGauge s.actualSphere
        (fun i => (collar.smoothA i).mono s.subsetDomain) s.smoothG s.smoothH s.inverse s.unitary
        (U j) (V j) K (Real.sqrt η) s.envelopeNonneg s.entries s.derivatives s.l2U s.l2V s.l3U
        hK (Real.sqrt_nonneg _) he s.boundU s.boundV s.boundU3
    refine ⟨n, ⟨f,hf,hread,hdegree,hsign⟩, ?_⟩
    simpa only [cs, sameLogRead, coulombPeriodConstant, Real.sq_sqrt collar.nonnegEta] using hsize
  choose k hdegree hnear using hloc
  obtain ⟨hconst, hlast⟩ := period_constant_and_endpoint_gap cs k
    (coulombPeriodConstant K) (collarJumpConstant C) η hnear hstep hsmall
  exact ⟨k,hdegree,hnear,hstep,hconst,hlast⟩

def ExpectedWholeB2770 : Prop := ActualInteriorLogStokes ∧ ActualOpenCollarIntegerConclusion

theorem the_original_smooth_physical_log_annulus_supplies_its_signed_stokes_and_integer_period :
    ExpectedWholeB2770 :=
  ⟨the_same_log_annulus_between_actual_interior_spheres_has_its_signed_stokes,
    the_same_smooth_log_neck_reads_its_integer_without_a_stokes_premise⟩

open Lean in
run_cmd do
  let env ← getEnv
  let std := #[``Classical.choice, ``Quot.sound, ``propext]
  let whole := ``the_original_smooth_physical_log_annulus_supplies_its_signed_stokes_and_integer_period
  let some decl := env.find? whole | throwError "B2770 missing actual whole"
  let some v := decl.value? (allowOpaque := true) | throwError "B2770 missing kernel proof"
  let ax ← collectAxioms whole
  unless decl.isTheorem && decl.levelParams.isEmpty && decl.type == .const ``ExpectedWholeB2770 [] &&
      !decl.type.hasSorry && !v.hasSorry && !v.hasMVar &&
      std.all ax.contains && ax.all std.contains && !(← getOptions).getBool `debug.skipKernelTC false do
    throwError "B2770 wrong exact whole type or nonstandard recursive axioms: {ax}"
  for (role,consumer,parent,origin) in #[
      ("UNIT_GREEN", ``physical_scalar_Green, ``the_same_original_unit_ball_has_its_actual_smooth_radial_green_formula,
        `KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsActualSmoothRadialGreenFormula),
      ("AFFINE_FOURTH_POWER", ``physical_scalar_Green, ``affine_pull_integral,
        `KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap),
      ("NATIVE_SIGMA", ``exact_native_measure_boundary_transport, ``sphereSurfaceMeasure_eq_toSphere,
        `KnotHolonomy.Dots.Development.SphereIntegration.NativeMeasure),
      ("LOCAL_CUTOFF", ``actual_signed_band_stokes, ``existsRadialCutoff,
        `KnotHolonomy.ProofExecution20261113.OriginalExactChernSimonsFluxHasItsActualGlobalClosedShell),
      ("GERM_EXTENSION", ``actual_signed_band_stokes, ``extendByCutoff,
        `KnotHolonomy.ProofExecution20261113.OriginalExactChernSimonsFluxHasItsActualGlobalClosedShell),
      ("CURVATURE_SQUARE", ``actual_curvature_dominates_dcs, ``the_original_chern_simons_differential_is_the_curvature_square,
        `KnotHolonomy.ProofExecution20261113.OriginalFourDimensionalChernSimonsDifferential),
      ("ACTUAL_ADJACENT_RAW_MASS", ``adjacent_actual_period_bound, ``adjacent_sphere_raw_annulus_bound,
        `KnotHolonomy.ProofExecution20261113.OriginalSameAnnularCurvatureControlsItsActualChernSimonsJumps),
      ("SAME_SIGNED_GAUGE_DEGREE", ``the_same_smooth_log_neck_reads_its_integer_without_a_stokes_premise,
        ``the_same_smooth_gauge_degree_feeds_its_actual_intrinsic_coulomb_read_bound,
        `KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod),
      ("SAME_PERIOD_GAP", ``the_same_smooth_log_neck_reads_its_integer_without_a_stokes_premise,
        ``period_constant_and_endpoint_gap,
        `KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsBoundTheirActualPeriodicAnnulusEnergy)] do
    unless (env.getModuleIdxFor? parent).map (fun i => env.header.moduleNames[i]!) == some origin do
      throwError "B2770 wrong resolved provider for {role}: {parent}"
    let some c := env.find? consumer | throwError "B2770 missing checked consumer {consumer}"
    let some w := c.value? (allowOpaque := true) | throwError "B2770 missing original consumer proof {consumer}"
    let occurrences ← IO.mkRef (#[] : Array Nat)
    let scan : BaseIO Unit := w.forEach fun e => do
      if e.isApp && e.getAppFn.isConstOf parent then
        occurrences.modify (·.push e.getAppNumArgs)
      else if e.isConstOf parent then occurrences.modify (·.push 0)
    liftM scan
    let rows ← occurrences.get
    let argc := rows.foldl max 0
    unless rows.size > 0 do throwError "B2770 original application absent {role}: {parent}"
    let count := (rows.filter (· == argc)).size
    logInfo m!"B2770_ACTUAL_CALL {parent} origin={origin} role={role} max_argc={argc} count_at_max={count}"
  logInfo "B2770_EXACT_INTERIOR_STOKES_AND_ORIGINAL_NECK_STD3"

end KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalLogAnnulusHasItsActualSignedChernSimonsStokes
