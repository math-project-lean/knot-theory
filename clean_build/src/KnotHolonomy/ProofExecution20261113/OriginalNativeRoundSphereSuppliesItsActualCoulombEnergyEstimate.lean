
import KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity
import KnotHolonomy.ProofExecution20261113.OriginalNativeLogAnnuliSupplyTheirActualGoodSpheres
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

noncomputable section
open Set Filter MeasureTheory Metric Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity
open OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature (frame3 frame4)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Dots.Development.SphereIntegration
  (sphereSurfaceMeasure radialDirection radialDirection_pos_smul)
open scoped InnerProductSpace ContDiff Manifold BigOperators ENNReal NNReal _root_.Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate

open private offOrigin native_radial_retraction_smooth native_unit_norm
  sphereCurveAmbient sphereCurveAmbient_zero sphereCurveAmbient_deriv from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity
open private frame_inner frame_first frame_norm from
  KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature
open private existsRadialCutoff from
  KnotHolonomy.ProofExecution20261113.OriginalExactChernSimonsFluxHasItsActualGlobalClosedShell
open private native_annulus_radial_integral from
  KnotHolonomy.ProofExecution20261113.OriginalNativeLogAnnuliSupplyTheirActualGoodSpheres

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

private def liftRadial (f : S3 → V) (x : E4) : V := f (radialDirection x)

private theorem liftRadial_smoothAt {f : S3 → V}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) {x : E4} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (liftRadial f) x := by
  let y : offOrigin := ⟨x, by simpa [offOrigin] using hx⟩
  have h : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, V) ∞ (liftRadial f) x :=
    (contMDiffAt_subtype_iff (U := offOrigin) (x := y)).mp
      ((hf.comp native_radial_retraction_smooth) y)
  exact h.contDiffAt

/-- The actual native normalized radial lift has zero derivative in the radial row. -/
theorem radialLift_has_zero_actual_radial_row
    (f : S3 → V) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f)
    (p : S3) (r : ℝ) (hr : 0 < r) :
    fderiv ℝ (liftRadial f) (r • (p : E4)) p = 0 := by
  have hp : (p : E4) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [native_unit_norm]
    exact one_ne_zero
  have hF := (liftRadial_smoothAt hf (smul_ne_zero hr.ne' hp)).differentiableAt (by simp)
  let q (t : ℝ) := (r + t) • (p : E4)
  have hQ : HasDerivAt q (p : E4) 0 := by
    simpa [q] using (((hasDerivAt_id (0 : ℝ)).const_add r).smul_const (p : E4))
  have hQ0 : q 0 = r • (p : E4) := by simp [q]
  have hc := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hQ hQ0.symm
  have hpNear : ∀ᶠ t : ℝ in 𝓝 0, 0 < r + t :=
    (isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds (by simpa using hr)
  have he : liftRadial f ∘ q =ᶠ[𝓝 0] fun _ : ℝ => f p := by
    filter_upwards [hpNear] with t ht
    change f (radialDirection ((r + t) • (p : E4))) = f p
    rw [radialDirection_pos_smul (r + t) ht p]
  have hd := hc.deriv
  rw [he.deriv_eq, deriv_const] at hd
  exact hd.symm

/-- The actual first transverse rows of the native radial lift are precisely
the same B2745 intrinsic directional reads, on the very same positive frame. -/
theorem radialLift_has_its_actual_transverse_rows
    (f : S3 → V) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f)
    (p : S3) (r : ℝ) (hr : 0 < r) (i : Fin 3) :
    fderiv ℝ (liftRadial f) (r • (p : E4)) (X i p) = r⁻¹ • sphereXd i f p := by
  have hp : (p : E4) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [native_unit_norm]
    exact one_ne_zero
  have hF := (liftRadial_smoothAt hf (smul_ne_zero hr.ne' hp)).differentiableAt (by simp)
  let q (t : ℝ) := r • sphereCurveAmbient p i t
  have hQ : HasDerivAt q (r • X i p) 0 := (sphereCurveAmbient_deriv p i).const_smul r
  have hQ0 : q 0 = r • (p : E4) := by simp only [q, sphereCurveAmbient_zero]
  have hc := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hQ hQ0.symm
  have he : liftRadial f ∘ q = fun t : ℝ => f (sphereTangentCurve p i t) := by
    funext t
    change f (radialDirection (r • (sphereTangentCurve p i t : E4))) =
      f (sphereTangentCurve p i t)
    rw [radialDirection_pos_smul r hr (sphereTangentCurve p i t)]
  rw [he] at hc
  have hd : r • fderiv ℝ (liftRadial f) (r • (p : E4)) (X i p) = sphereXd i f p := by
    rw [← map_smul]
    exact hc.deriv.symm
  calc
    _ = r⁻¹ • (r • fderiv ℝ (liftRadial f) (r • (p : E4)) (X i p)) := by
      rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    _ = _ := congrArg (fun v : V => r⁻¹ • v) hd

private theorem actual_frame_orthonormal (p : S3) : Orthonormal ℝ (frame4 p) :=
  orthonormal_iff_ite.2 (fun i j => frame_inner p i j)

private def actual_frame_basis (p : S3) : Module.Basis (Fin 4) ℝ E4 :=
  basisOfLinearIndependentOfCardEqFinrank (actual_frame_orthonormal p).linearIndependent (by simp [E4])

private theorem actual_frame_basis_eq (p : S3) :
    ⇑(actual_frame_basis p) = frame4 p :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

private def actual_frame_OB (p : S3) : OrthonormalBasis (Fin 4) ℝ E4 :=
  (actual_frame_basis p).toOrthonormalBasis (by
    rw [actual_frame_basis_eq]
    exact actual_frame_orthonormal p)

private theorem actual_frame_OB_eq (p : S3) : ⇑(actual_frame_OB p) = frame4 p := by
  rw [actual_frame_OB, Module.Basis.coe_toOrthonormalBasis, actual_frame_basis_eq]

private theorem actual_frame_vector_expansion (p : S3) (v : E4) :
    (∑ i : Fin 4, ⟪frame4 p i, v⟫_ℝ • frame4 p i) = v := by
  simpa only [actual_frame_OB_eq] using (actual_frame_OB p).sum_repr' v

private theorem actual_frame_bounds_operator (p : S3) (L : E4 →L[ℝ] V) :
    ‖L‖ ≤ ∑ i : Fin 4, ‖L (frame4 p i)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound L (Finset.sum_nonneg fun i _ => norm_nonneg _) ?_
  intro v
  conv_lhs => rw [← actual_frame_vector_expansion p v]
  rw [map_sum]
  calc
    ‖∑ i : Fin 4, L (⟪frame4 p i, v⟫_ℝ • frame4 p i)‖ ≤
        ∑ i : Fin 4, ‖L (⟪frame4 p i, v⟫_ℝ • frame4 p i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin 4, |⟪frame4 p i, v⟫_ℝ| * ‖L (frame4 p i)‖ := by
      simp only [map_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin 4, ‖v‖ * ‖L (frame4 p i)‖ := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa only [frame_norm, one_mul] using abs_real_inner_le_norm (frame4 p i) v
    _ = (∑ i : Fin 4, ‖L (frame4 p i)‖) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]

/-- Native radial lift derivative bound in the same ordered physical coframe. -/
theorem radialLift_actual_operator_is_bounded_by_the_same_directional_reads
    (f : S3 → V) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f)
    (p : S3) (r : ℝ) (hr : 0 < r) :
    ‖fderiv ℝ (liftRadial f) (r • (p : E4))‖ ≤
      r⁻¹ * ∑ i : Fin 3, ‖sphereXd i f p‖ := by
  calc
    _ ≤ ∑ i : Fin 4, ‖fderiv ℝ (liftRadial f) (r • (p : E4)) (frame4 p i)‖ :=
      actual_frame_bounds_operator p _
    _ = _ := by
      rw [Fin.sum_univ_succ, frame_first, radialLift_has_zero_actual_radial_row f hf p r hr,
        norm_zero, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖fderiv ℝ (liftRadial f) (r • (p : E4)) (frame3 p i)‖ =
        r⁻¹ * ‖sphereXd i f p‖
      rw [← the_same_native_X_is_its_actual_positive_frame p i,
        radialLift_has_its_actual_transverse_rows f hf p r hr i, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]

/-- Exact radial Tonelli for the same native sphere and actual ambient volume. -/
theorem the_same_native_ordinary_annulus_has_its_actual_radial_lintegral
    (density : E4 → ℝ≥0∞) (hdensity : Measurable density) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ x in {x : E4 | ‖x‖ ∈ Ioo a b}, density x) =
      ∫⁻ r in Ioo a b, ENNReal.ofReal (r ^ 3) *
        (∫⁻ p : S3, density (r • (p : E4)) ∂sphereSurfaceMeasure) := by
  simpa only [sub_zero, zero_add, Real.exp_log ha, Real.exp_log hb] using
    native_annulus_radial_integral (0 : E4) density hdensity (Real.log a) (Real.log b)

/-- True original nonabelian curvature, in the same ordered round frame as B2745.
The antisymmetric part is the covariant J, not a raw noncoordinate derivative. -/
def nativeCurvature (b : IntrinsicOneFormCoefficients) (p : S3) (i j : Fin 3) : V :=
  sphereNabla b p i j - sphereNabla b p j i + bracket (b i p) (b j p)

theorem the_same_native_curvature_has_its_original_matrix_read
    (b : IntrinsicOneFormCoefficients) (p : S3) (i j : Fin 3) :
    matrixRead (nativeCurvature b p i j) =
      matrixRead (sphereNabla b p i j) - matrixRead (sphereNabla b p j i) +
        (matrixRead (b i p) * matrixRead (b j p) - matrixRead (b j p) * matrixRead (b i p)) := by
  obtain ⟨_,hsub,hadd,hbr,_⟩ :=
    OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_original_adjoint_rows_read_the_same_unitary_matrix
  rw [nativeCurvature, hadd, hsub, hbr]

private def outerShell : Set E4 := {x : E4 | ‖x‖ ∈ Ioo (1/2 : ℝ) (3/2)}
private def innerShell : Set E4 := {x : E4 | ‖x‖ ∈ Ioo (3/4 : ℝ) (5/4)}

private theorem outerShell_measurable : MeasurableSet outerShell :=
  continuous_norm.measurable measurableSet_Ioo

private theorem innerShell_measurable : MeasurableSet innerShell :=
  continuous_norm.measurable measurableSet_Ioo

private theorem norm_native_radius_smul (p : S3) (r : ℝ) (hr : 0 < r) :
    ‖r • (p : E4)‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg hr.le, native_unit_norm, mul_one]

private def cutoffLift (χ : E4 → ℝ) (f : S3 → V) (x : E4) : V :=
  χ x • liftRadial f x

private theorem cutoffLift_locally_zero {χ : E4 → ℝ} (f : S3 → V)
    {x : E4} (hx : x ∉ tsupport χ) :
    cutoffLift χ f =ᶠ[𝓝 x] fun _ : E4 => (0 : V) := by
  have hn : (tsupport χ)ᶜ ∈ 𝓝 x := (isClosed_tsupport χ).isOpen_compl.mem_nhds hx
  filter_upwards [hn] with y hy
  simp [cutoffLift, image_eq_zero_of_notMem_tsupport hy]

private theorem cutoffLift_smooth_compact {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hcomp : HasCompactSupport χ) (hSupp : tsupport χ ⊆ outerShell)
    {f : S3 → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) :
    ContDiff ℝ ∞ (cutoffLift χ f) ∧ HasCompactSupport (cutoffLift χ f) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, hcomp.smul_right (f' := liftRadial f)⟩
  by_cases h : x = 0
  · have hz : x ∉ tsupport χ := by
      intro hx
      have hh : (1/2 : ℝ) < ‖x‖ := (hSupp hx).1
      rw [h, norm_zero] at hh
      norm_num at hh
    exact contDiffAt_const.congr_of_eventuallyEq (cutoffLift_locally_zero f hz)
  · exact hχ.contDiffAt.smul (liftRadial_smoothAt hf h)

private theorem cutoffLift_fderiv_zero_outside {χ : E4 → ℝ} (f : S3 → V)
    (hs : tsupport χ ⊆ outerShell) {x : E4} (hx : x ∉ outerShell) :
    fderiv ℝ (cutoffLift χ f) x = 0 := by
  rw [(cutoffLift_locally_zero f (fun h => hx (hs h))).fderiv_eq]
  exact fderiv_const_apply (0 : V)

private theorem cutoffLift_at_plateau {χ : E4 → ℝ} (f : S3 → V)
    (hone : ∀ x ∈ innerShell, χ x = 1) (p : S3) (r : ℝ)
    (hr : r ∈ Ioo (3/4 : ℝ) (5/4)) :
    cutoffLift χ f (r • (p : E4)) = f p := by
  have hr0 : 0 < r := (by norm_num : (0 : ℝ) < 3/4).trans hr.1
  have hregion : r • (p : E4) ∈ innerShell := by
    change ‖r • (p : E4)‖ ∈ Ioo (3/4 : ℝ) (5/4)
    rw [norm_native_radius_smul p r hr0]
    exact hr
  rw [cutoffLift, hone _ hregion, one_smul, liftRadial, radialDirection_pos_smul r hr0 p]

private theorem cutoffLift_deriv_bound_on_the_same_outer_shell
    {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχRange : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) (hχD : ∀ x, ‖fderiv ℝ χ x‖ ≤ M)
    {f : S3 → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f)
    (p : S3) (r : ℝ) (hr : r ∈ Ioo (1/2 : ℝ) (3/2)) :
    ‖fderiv ℝ (cutoffLift χ f) (r • (p : E4))‖ ≤
      2 * (∑ i : Fin 3, ‖sphereXd i f p‖) + M * ‖f p‖ := by
  let x := r • (p : E4)
  have hr0 : 0 < r := (by norm_num : (0 : ℝ) < 1/2).trans hr.1
  have hp : (p : E4) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [native_unit_norm]
    exact one_ne_zero
  have hx : x ≠ 0 := smul_ne_zero hr0.ne' hp
  have hg : liftRadial f x = f p := by
    change f (radialDirection (r • (p : E4))) = f p
    rw [radialDirection_pos_smul r hr0 p]
  have hχdiff : DifferentiableAt ℝ χ x := hχ.differentiable (by simp) x
  have hGdiff := (liftRadial_smoothAt hf hx).differentiableAt (by simp)
  have hR : r⁻¹ ≤ 2 := by
    rw [← one_div]
    exact (div_le_iff₀ hr0).2 (by linarith [hr.1])
  have hD : ‖fderiv ℝ (liftRadial f) x‖ ≤ 2 * ∑ i : Fin 3, ‖sphereXd i f p‖ :=
    (radialLift_actual_operator_is_bounded_by_the_same_directional_reads f hf p r hr0).trans
      (mul_le_mul_of_nonneg_right hR (Finset.sum_nonneg fun i _ => norm_nonneg _))
  change ‖fderiv ℝ (χ • liftRadial f) x‖ ≤ _
  rw [fderiv_smul hχdiff hGdiff, hg]
  have ha : ‖χ x • fderiv ℝ (liftRadial f) x‖ ≤ 2 * ∑ i : Fin 3, ‖sphereXd i f p‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => norm_nonneg _)) ?_
    intro v
    rw [_root_.smul_apply, norm_smul, Real.norm_of_nonneg (hχRange x).1]
    have hv := (fderiv ℝ (liftRadial f) x).le_opNorm v
    calc
      _ ≤ ‖fderiv ℝ (liftRadial f) x v‖ :=
        mul_le_of_le_one_left (norm_nonneg (fderiv ℝ (liftRadial f) x v)) (hχRange x).2
      _ ≤ _ := hv.trans (mul_le_mul_of_nonneg_right hD (norm_nonneg v))
  have hb : ‖(fderiv ℝ χ x).smulRight (f p)‖ ≤ M * ‖f p‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg _)) (fun v => ?_)
    rw [ContinuousLinearMap.smulRight_apply, norm_smul]
    calc
      ‖fderiv ℝ χ x v‖ * ‖f p‖ ≤ (‖fderiv ℝ χ x‖ * ‖v‖) * ‖f p‖ :=
        mul_le_mul_of_nonneg_right ((fderiv ℝ χ x).le_opNorm v) (norm_nonneg _)
      _ ≤ (M * ‖v‖) * ‖f p‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hχD x) (norm_nonneg _)) (norm_nonneg _)
      _ = (M * ‖f p‖) * ‖v‖ := by ac_rfl
  exact (norm_add_le (χ x • fderiv ℝ (liftRadial f) x)
    ((fderiv ℝ χ x).smulRight (f p))).trans (add_le_add ha hb)

private def rawDirectionalEnergyDensity (f : S3 → V) (p : S3) : ℝ :=
  ‖f p‖ ^ 2 + ∑ i : Fin 3, ‖sphereXd i f p‖ ^ 2

private theorem rawDirectionalEnergyDensity_nonneg (f : S3 → V) (p : S3) :
    0 ≤ rawDirectionalEnergyDensity f p :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem cutoffLift_deriv_square_bound_on_the_same_outer_shell
    {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχRange : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) (hχD : ∀ x, ‖fderiv ℝ χ x‖ ≤ M)
    {f : S3 → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f)
    (p : S3) (r : ℝ) (hr : r ∈ Ioo (1/2 : ℝ) (3/2)) :
    ‖fderiv ℝ (cutoffLift χ f) (r • (p : E4))‖ ^ 2 ≤
      (2 * M ^ 2 + 24) * rawDirectionalEnergyDensity f p := by
  let a := ‖sphereXd 0 f p‖
  let b := ‖sphereXd 1 f p‖
  let c := ‖sphereXd 2 f p‖
  let z := ‖f p‖
  have hle := cutoffLift_deriv_bound_on_the_same_outer_shell hχ hχRange hM hχD hf p r hr
  rw [Fin.sum_univ_three] at hle
  have hnorm : 0 ≤ ‖fderiv ℝ (cutoffLift χ f) (r • (p : E4))‖ :=
    norm_nonneg (fderiv ℝ (cutoffLift χ f) (r • (p : E4)))
  have hsq := (sq_le_sq₀ hnorm (hnorm.trans hle)).2 hle
  change ‖fderiv ℝ (cutoffLift χ f) (r • (p : E4))‖ ^ 2 ≤ _ at hsq
  have hs : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
    nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]
  have hpart : (2*(a+b+c)+M*z)^2 ≤ 8*(a+b+c)^2 + 2*M^2*z^2 := by
    nlinarith [sq_nonneg (2*(a+b+c)-M*z)]
  calc
    _ ≤ (2*(a+b+c)+M*z)^2 := hsq
    _ ≤ _ := by
      rw [rawDirectionalEnergyDensity, Fin.sum_univ_three]
      change (2*(a+b+c)+M*z)^2 ≤ (2*M^2+24)*(z^2+(a^2+b^2+c^2))
      have hsum := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 8)
      nlinarith [hpart, hsum, mul_nonneg (sq_nonneg M) (show 0 ≤ a^2+b^2+c^2 from by positivity),
        sq_nonneg z]

open private sphere_value_has_its_actual_smooth_ambient_extension Xd_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity

private theorem intrinsic_Xd_continuous {f : S3 → V}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (i : Fin 3) : Continuous (sphereXd i f) := by
  obtain ⟨F,hF,hEq⟩ := sphere_value_has_its_actual_smooth_ambient_extension hf
  have hcd : Continuous (fun p : S3 => Xd i F p) :=
    (Xd_smooth i hF).continuous.comp continuous_subtype_val
  exact hcd.congr (fun p => the_same_read_of_any_ambient_extension_is_the_intrinsic_tangent_jet i p
    (hF.differentiable (by simp) p) hEq)

private theorem rawDirectionalEnergyDensity_continuous {f : S3 → V}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) : Continuous (rawDirectionalEnergyDensity f) := by
  unfold rawDirectionalEnergyDensity
  apply (hf.continuous.norm.pow 2).add
  exact continuous_finsetSum _ (fun i _ => (intrinsic_Xd_continuous hf i).norm.pow 2)

private theorem native_radial_ambient_norm_floor
    {χ : E4 → ℝ} {f : S3 → V} (hU : ContDiff ℝ ∞ (cutoffLift χ f))
    (hone : ∀ x ∈ innerShell, χ x = 1) :
    (1/8 : ℝ≥0∞) * (∫⁻ p : S3, ENNReal.ofReal (‖f p‖ ^ 4) ∂sphereSurfaceMeasure) ≤
      ∫⁻ x : E4, ENNReal.ofReal (‖cutoffLift χ f x‖ ^ 4) := by
  let S := ∫⁻ p : S3, ENNReal.ofReal (‖f p‖ ^ 4) ∂sphereSurfaceMeasure
  let U := cutoffLift χ f
  let density (x : E4) := ENNReal.ofReal (‖U x‖ ^ 4)
  have hMeas : Measurable density := (hU.continuous.norm.pow 4).measurable.ennreal_ofReal
  have hvol : (volume : Measure ℝ) (Ioo (3/4 : ℝ) (5/4)) = (1/2 : ℝ≥0∞) := by
    rw [Real.volume_Ioo, show (5/4 : ℝ) - 3/4 = 1/2 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  calc
    _ = ∫⁻ _ in Ioo (3/4 : ℝ) (5/4), (1/4 : ℝ≥0∞) * S := by
      rw [setLIntegral_const, hvol]
      have h8 : (1/8 : ℝ≥0∞) = ENNReal.ofReal (1/8 : ℝ) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
      have h4 : (1/4 : ℝ≥0∞) = ENNReal.ofReal (1/4 : ℝ) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
      have h2 : (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2 : ℝ) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
      have hFrac : (1/8 : ℝ≥0∞) = (1/4:ℝ≥0∞)*(1/2:ℝ≥0∞) := by
        rw [h8, h4, h2, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/4)]
        norm_num
      rw [hFrac]
      ac_rfl
    _ ≤ ∫⁻ r in Ioo (3/4 : ℝ) (5/4), ENNReal.ofReal (r ^ 3) *
        (∫⁻ p : S3, density (r • (p : E4)) ∂sphereSurfaceMeasure) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro r hr
      have he : (∫⁻ p : S3, density (r • (p : E4)) ∂sphereSurfaceMeasure) = S := by
        apply lintegral_congr
        intro p
        change ENNReal.ofReal (‖cutoffLift χ f (r • (p : E4))‖ ^ 4) =
          ENNReal.ofReal (‖f p‖ ^ 4)
        rw [cutoffLift_at_plateau f hone p r hr]
      rw [he]
      have hh : (1/4 : ℝ) ≤ r ^ 3 := by
        calc
          _ ≤ (3/4 : ℝ) ^ 3 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) hr.1.le 3
      have h := ENNReal.ofReal_le_ofReal hh
      have hq : ENNReal.ofReal (1/4 : ℝ) = (1/4 : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      rw [hq] at h
      exact mul_le_mul' h le_rfl
    _ = ∫⁻ x in innerShell, density x :=
      (the_same_native_ordinary_annulus_has_its_actual_radial_lintegral density hMeas
        (a := (3/4 : ℝ)) (b := (5/4 : ℝ)) (by norm_num) (by norm_num)).symm
    _ ≤ ∫⁻ x, density x := setLIntegral_le_lintegral innerShell density

private theorem generic_operator_norm_sq_continuous {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : E4 → E4 →L[ℝ] Y) (hT : Continuous T) :
    Continuous (fun x : E4 => ‖T x‖ ^ 2) :=
  hT.norm.pow 2

private theorem native_radial_ambient_derivative_ceiling
    {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχRange : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hSupp : tsupport χ ⊆ outerShell)
    {M : ℝ} (hM : 0 ≤ M) (hχD : ∀ x, ‖fderiv ℝ χ x‖ ≤ M)
    {f : S3 → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f)
    (hU : ContDiff ℝ ∞ (cutoffLift χ f)) :
    (∫⁻ x : E4, ENNReal.ofReal (‖fderiv ℝ (cutoffLift χ f) x‖ ^ 2)) ≤
      (4 : ℝ≥0∞) * ENNReal.ofReal (2 * M ^ 2 + 24) *
        (∫⁻ p : S3, ENNReal.ofReal (rawDirectionalEnergyDensity f p) ∂sphereSurfaceMeasure) := by
  let U := cutoffLift χ f
  let density (x : E4) := ENNReal.ofReal (‖fderiv ℝ U x‖ ^ 2)
  let energy (p : S3) := ENNReal.ofReal (rawDirectionalEnergyDensity f p)
  let C := ENNReal.ofReal (2 * M ^ 2 + 24)
  let S := ∫⁻ p : S3, energy p ∂sphereSurfaceMeasure
  have hFD : Continuous (fderiv ℝ U) := (hU.fderiv_right (m := ∞) (by simp)).continuous
  have hSq := generic_operator_norm_sq_continuous (Y := V) (fderiv ℝ U) hFD
  have hMdensity : Measurable density := hSq.measurable.ennreal_ofReal
  have hMEnergy : Measurable energy :=
    (rawDirectionalEnergyDensity_continuous hf).measurable.ennreal_ofReal
  have hD : ∀ x ∉ outerShell, density x = 0 := by
    intro x hx
    change ENNReal.ofReal (‖fderiv ℝ (cutoffLift χ f) x‖ ^ 2) = 0
    rw [cutoffLift_fderiv_zero_outside f hSupp hx]
    have h0 : ‖(0 : E4 →L[ℝ] V)‖ = 0 := by
      apply le_antisymm
      · exact ContinuousLinearMap.opNorm_le_bound _ le_rfl (fun v => by
          simp only [_root_.zero_apply, norm_zero, zero_mul, le_refl])
      · exact norm_nonneg (0 : E4 →L[ℝ] V)
    simp only [h0, zero_pow (by decide : (2:ℕ) ≠ 0), ENNReal.ofReal_zero]
  have hSupport : outerShell.indicator density = density := by
    funext x
    by_cases hx : x ∈ outerShell
    · exact Set.indicator_of_mem hx density
    · rw [Set.indicator_of_notMem hx, hD x hx]
  have hvol : (volume : Measure ℝ) (Ioo (1/2 : ℝ) (3/2)) = (1 : ℝ≥0∞) := by
    rw [Real.volume_Ioo]
    norm_num
  calc
    _ = ∫⁻ x in outerShell, density x := by
      rw [← lintegral_indicator outerShell_measurable, hSupport]
    _ = ∫⁻ r in Ioo (1/2 : ℝ) (3/2), ENNReal.ofReal (r ^ 3) *
        (∫⁻ p : S3, density (r • (p : E4)) ∂sphereSurfaceMeasure) :=
      the_same_native_ordinary_annulus_has_its_actual_radial_lintegral density hMdensity
        (a := (1/2 : ℝ)) (b := (3/2 : ℝ)) (by norm_num) (by norm_num)
    _ ≤ ∫⁻ _ in Ioo (1/2 : ℝ) (3/2), (4 : ℝ≥0∞) * (C * S) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro r hr
      have hRad : ENNReal.ofReal (r ^ 3) ≤ (4 : ℝ≥0∞) := by
        have hh : r ^ 3 ≤ 4 := by
          calc
            _ ≤ (3/2 : ℝ)^3 :=
              pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 1/2).trans hr.1.le) hr.2.le 3
            _ ≤ _ := by norm_num
        have h := ENNReal.ofReal_le_ofReal hh
        norm_num at h ⊢
        exact h
      have hInner : (∫⁻ p : S3, density (r • (p : E4)) ∂sphereSurfaceMeasure) ≤ C * S := by
        rw [← lintegral_const_mul C hMEnergy]
        apply lintegral_mono
        intro p
        change ENNReal.ofReal (‖fderiv ℝ (cutoffLift χ f) (r • (p : E4))‖ ^ 2) ≤
          ENNReal.ofReal (2*M^2+24) * ENNReal.ofReal (rawDirectionalEnergyDensity f p)
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*M^2+24)]
        exact ENNReal.ofReal_le_ofReal
          (cutoffLift_deriv_square_bound_on_the_same_outer_shell hχ hχRange hM hχD hf p r hr)
      exact mul_le_mul' hRad hInner
    _ = _ := by rw [setLIntegral_const, hvol, mul_one, ← mul_assoc]

local instance : CompactSpace S3 :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E4) 1)

private theorem ofReal_power_nonnegative (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    ENNReal.ofReal (x ^ m) = ENNReal.ofReal x ^ m := by
  induction m with
  | zero => simp
  | succ m hm =>
    rw [pow_succ, pow_succ, ENNReal.ofReal_mul (pow_nonneg hx m), hm]

private theorem lintegral_norm_power_eq_lp_power
    {Z Y : Type*} [MeasurableSpace Z] [NormedAddCommGroup Y]
    {μ : Measure Z} {f : Z → Y} (hf : AEStronglyMeasurable f μ)
    (k : ℕ) (hk : k ≠ 0) :
    (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ k) ∂μ) = eLpNorm f k μ ^ k := by
  have hE : ∀ z, ENNReal.ofReal (‖f z‖ ^ k) = ‖f z‖ₑ ^ k := by
    intro z
    rw [ofReal_power_nonnegative _ (norm_nonneg _), ofReal_norm]
  simp_rw [hE]
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (k : ℝ≥0))
    (by exact_mod_cast hk) hf
  simpa only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] using h.symm

private theorem third_cutoff_derivative_bound
    {χ : E4 → ℝ} (hS : ContDiff ℝ ∞ χ) (hC : HasCompactSupport χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖fderiv ℝ χ x‖ ≤ M := by
  obtain ⟨M,hM,hy⟩ := hC.exists_bound_iteratedFDeriv hS 1
  refine ⟨M,hM,?_⟩
  intro x
  simpa only [norm_iteratedFDeriv_one] using hy 1 le_rfl x

/-- Genuine intrinsic S³ critical L⁴ control from the same native volume, with
no unknown sphere Sobolev constant assumed. The local auxiliary E4 function is
the original radial lift on the plateau and has ambient compact support. -/
theorem the_same_native_smooth_scalar_coefficient_has_its_actual_L4_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : S3 → V), ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f →
        (∫ p : S3, ‖f p‖ ^ 4 ∂sphereSurfaceMeasure) ≤
          C * (∫ p : S3, rawDirectionalEnergyDensity f p ∂sphereSurfaceMeasure) ^ 2 := by
  obtain ⟨χ,hχ,hC,hS,hRange,hOne⟩ :=
    existsRadialCutoff (0:E4) (l:=1/2) (a:=3/4) (b:=5/4) (u:=3/2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hSupp : tsupport χ ⊆ outerShell := by simpa only [outerShell, sub_zero] using hS
  have hone : ∀ x ∈ innerShell, χ x = 1 := by
    intro x hx
    change ‖x‖ ∈ Ioo (3/4 : ℝ) (5/4) at hx
    exact hOne x (by simpa only [sub_zero] using hx)
  obtain ⟨M,hM,hD⟩ := third_cutoff_derivative_bound hχ hC
  let K : ℝ≥0 := MeasureTheory.SNormLESNormFDerivOfEqConst V (volume : Measure E4) 2
  let D : ℝ := 2*M^2+24
  let C : ℝ := 8*(K : ℝ)^4*(4*D)^2+1
  have hDnonneg : 0 ≤ D := by unfold D; positivity
  have hCpos : 0 < C := by unfold C; positivity
  refine ⟨C,hCpos,?_⟩
  intro f hf
  obtain ⟨hU,hCompact⟩ := cutoffLift_smooth_compact hχ hC hSupp hf
  let U := cutoffLift χ f
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by simp)
  have hSobo := MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq (F := V) (volume : Measure E4)
    hU1 hCompact (p := 2) (p' := 4) (by norm_num) (by simp [E4]) (by simp [E4]; norm_num)
  change eLpNorm U 4 volume ≤ (K : ℝ≥0∞) * eLpNorm (fderiv ℝ U) 2 volume at hSobo
  have hULp4 : (∫⁻ x : E4, ENNReal.ofReal (‖U x‖ ^ 4)) = eLpNorm U 4 volume ^ 4 := by
    exact lintegral_norm_power_eq_lp_power hU.continuous.aestronglyMeasurable 4 (by decide)
  have hDLp2 : (∫⁻ x : E4, ENNReal.ofReal (‖fderiv ℝ U x‖ ^ 2)) =
      eLpNorm (fderiv ℝ U) 2 volume ^ 2 := by
    exact lintegral_norm_power_eq_lp_power
      (hU.fderiv_right (m:=∞) (by simp)).continuous.aestronglyMeasurable 2 (by decide)
  let E := ∫ p : S3, rawDirectionalEnergyDensity f p ∂sphereSurfaceMeasure
  let A := ∫ p : S3, ‖f p‖ ^ 4 ∂sphereSurfaceMeasure
  have hE0 : 0 ≤ E := integral_nonneg (rawDirectionalEnergyDensity_nonneg f)
  have hA0 : 0 ≤ A := integral_nonneg (fun p => by positivity)
  have hiE : Integrable (rawDirectionalEnergyDensity f) sphereSurfaceMeasure :=
    (rawDirectionalEnergyDensity_continuous hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiA : Integrable (fun p : S3 => ‖f p‖ ^ 4) sphereSurfaceMeasure :=
    (hf.continuous.norm.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEt : ENNReal.ofReal E = ∫⁻ p : S3, ENNReal.ofReal (rawDirectionalEnergyDensity f p) ∂sphereSurfaceMeasure :=
    ofReal_integral_eq_lintegral_ofReal hiE (Filter.Eventually.of_forall (rawDirectionalEnergyDensity_nonneg f))
  have hAt : ENNReal.ofReal A = ∫⁻ p : S3, ENNReal.ofReal (‖f p‖ ^ 4) ∂sphereSurfaceMeasure :=
    ofReal_integral_eq_lintegral_ofReal hiA (Filter.Eventually.of_forall fun p => by positivity)
  have hFloor := native_radial_ambient_norm_floor hU hone
  have hCeil := native_radial_ambient_derivative_ceiling hχ hRange hSupp hM hD hf hU
  rw [← hAt, hULp4] at hFloor
  rw [← hEt, hDLp2] at hCeil
  change eLpNorm (fderiv ℝ U) 2 volume ^ 2 ≤ (4 : ℝ≥0∞) * ENNReal.ofReal D * ENNReal.ofReal E at hCeil
  have hPow := pow_le_pow_left₀ (show 0 ≤ eLpNorm U 4 volume from zero_le) hSobo 4
  rw [mul_pow] at hPow
  have h4square : eLpNorm (fderiv ℝ U) 2 volume ^ 4 = (eLpNorm (fderiv ℝ U) 2 volume ^ 2) ^ 2 := by
    rw [← pow_mul]
  rw [h4square] at hPow
  have h0 := hFloor.trans (hPow.trans
    (mul_le_mul' le_rfl (pow_le_pow_left₀ (show 0 ≤ eLpNorm (fderiv ℝ U) 2 volume ^ 2 from zero_le) hCeil 2)))
  have hmain : ENNReal.ofReal A ≤ ENNReal.ofReal (8*(K : ℝ)^4*(4*D)^2*E^2) := by
    calc
      ENNReal.ofReal A = (8:ℝ≥0∞) * ((1/8:ℝ≥0∞) * ENNReal.ofReal A) := by
        rw [one_div]
        exact (ENNReal.mul_inv_cancel_left (a := (8:ℝ≥0∞)) (b := ENNReal.ofReal A) (by norm_num) (by simp)).symm
      _ ≤ (8:ℝ≥0∞) * ((K : ℝ≥0∞)^4 * ((4:ℝ≥0∞)*ENNReal.ofReal D*ENNReal.ofReal E)^2) :=
        mul_le_mul' le_rfl h0
      _ = _ := by
        have h4D : ENNReal.ofReal (4*D) = (4:ℝ≥0∞)*ENNReal.ofReal D := by
          rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
          norm_num
        have h8K : ENNReal.ofReal (8*(K:ℝ)^4) = (8:ℝ≥0∞)*(K:ℝ≥0∞)^4 := by
          rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8), ofReal_power_nonnegative _ K.coe_nonneg,
            ENNReal.ofReal_coe_nnreal]
          norm_num
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 8*(K : ℝ)^4*(4*D)^2),
            ENNReal.ofReal_mul (by positivity : 0 ≤ 8*(K : ℝ)^4), h8K,
            ofReal_power_nonnegative _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hDnonneg),
            ofReal_power_nonnegative _ hE0, h4D]
        simp only [mul_pow, mul_assoc]
  have ht : A ≤ 8*(K : ℝ)^4*(4*D)^2*E^2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmain
  exact ht.trans (by unfold C; nlinarith [sq_nonneg E])

open private q q3 from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity

private theorem sq_norm_add_le_twice
    {Z : Type*} [NormedAddCommGroup Z] (x y : Z) :
    ‖x+y‖ ^ 2 ≤ 2*(‖x‖^2+‖y‖^2) := by
  calc
    _ ≤ (‖x‖+‖y‖)^2 :=
      (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 (norm_add_le x y)
    _ ≤ _ := by nlinarith [sq_nonneg (‖x‖-‖y‖)]

private theorem sq_norm_sub_le_twice
    {Z : Type*} [NormedAddCommGroup Z] (x y : Z) :
    ‖x-y‖ ^ 2 ≤ 2*(‖x‖^2+‖y‖^2) := by
  simpa only [sub_eq_add_neg, norm_neg] using sq_norm_add_le_twice x (-y)

/-- The same actual squared H¹ energy, not a new norm or assumed bound. -/
def nativeH1Density (b : IntrinsicOneFormCoefficients) (p : S3) : ℝ :=
  sphereNablaNormSq b p + sphereOneFormNormSq b p

def nativeH1Energy (b : IntrinsicOneFormCoefficients) : ℝ :=
  ∫ p : S3, nativeH1Density b p ∂sphereSurfaceMeasure

def nativeOneFormL4Density (b : IntrinsicOneFormCoefficients) (p : S3) : ℝ :=
  ∑ j : Fin 3, ‖b j p‖ ^ 4

def nativeOneFormL4Mass (b : IntrinsicOneFormCoefficients) : ℝ :=
  ∫ p : S3, nativeOneFormL4Density b p ∂sphereSurfaceMeasure

def nativeNonlinearCurvatureDensity (b : IntrinsicOneFormCoefficients) (p : S3) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, ‖nativeCurvature b p i j‖ ^ 2

private def nativeBracketDensity (b : IntrinsicOneFormCoefficients) (p : S3) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, ‖bracket (b i p) (b j p)‖ ^ 2

private theorem sphereNablaNormSq_nonnegative (b : IntrinsicOneFormCoefficients) (p : S3) :
    0 ≤ sphereNablaNormSq b p := by
  rw [the_same_native_round_gradient_norm_is_its_actual_ordered_sum b p]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

private theorem sphereOneFormNormSq_eq_ordered_sum (b : IntrinsicOneFormCoefficients) (p : S3) :
    sphereOneFormNormSq b p = ∑ j : Fin 3, ‖b j p‖ ^ 2 := by
  simp only [sphereOneFormNormSq, q3, q, Fin.sum_univ_three]

private theorem nativeH1Density_nonnegative (b : IntrinsicOneFormCoefficients) (p : S3) :
    0 ≤ nativeH1Density b p := by
  unfold nativeH1Density
  rw [sphereOneFormNormSq_eq_ordered_sum b p]
  exact add_nonneg (sphereNablaNormSq_nonnegative b p) (Finset.sum_nonneg fun _ _ => sq_nonneg _)


private theorem actual_eps_squared_le
    {Y : Type*} [NormedAddCommGroup Y] (b : Fin 3 → Y) (j : Fin 3) :
    (∑ i : Fin 3, ‖epsAct b i j‖^2) ≤ ∑ i : Fin 3, ‖b i‖^2 := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases j
  · change ‖(0:Y)‖^2 + ‖-b 2‖^2 + ‖b 1‖^2 ≤ _
    simp only [norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add, norm_neg]
    linarith only [sq_nonneg ‖b 0‖]
  · change ‖b 2‖^2 + ‖(0:Y)‖^2 + ‖-b 0‖^2 ≤ _
    simp only [norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, norm_neg]
    linarith only [sq_nonneg ‖b 1‖]
  · change ‖-b 1‖^2 + ‖b 0‖^2 + ‖(0:Y)‖^2 ≤ _
    simp only [norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, norm_neg]
    linarith only [sq_nonneg ‖b 2‖]

set_option maxHeartbeats 1000000 in
private theorem actual_raw_coefficient_energy_is_controlled_by_covariant_energy
    (b : IntrinsicOneFormCoefficients) (p : S3) (j : Fin 3) :
    rawDirectionalEnergyDensity (b j) p ≤ 3 * nativeH1Density b p := by
  let D := sphereNablaNormSq b p
  let B := sphereOneFormNormSq b p
  have hb : 0 ≤ B := by
    change 0 ≤ sphereOneFormNormSq b p
    rw [sphereOneFormNormSq_eq_ordered_sum b p]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD : 0 ≤ D := sphereNablaNormSq_nonnegative b p
  have hrow : (∑ i : Fin 3, ‖sphereNabla b p i j‖ ^ 2) ≤ D := by
    change (∑ i : Fin 3, ‖sphereNabla b p i j‖ ^ 2) ≤ sphereNablaNormSq b p
    rw [the_same_native_round_gradient_norm_is_its_actual_ordered_sum b p]
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖sphereNabla b p i k‖) (Finset.mem_univ j)
  have hf : ‖b j p‖ ^ 2 ≤ B := by
    change ‖b j p‖ ^ 2 ≤ sphereOneFormNormSq b p
    rw [sphereOneFormNormSq_eq_ordered_sum b p]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖b k p‖) (Finset.mem_univ j)
  have he : (∑ i : Fin 3, ‖epsAct (fun k => b k p) i j‖ ^ 2) ≤ B := by
    change (∑ i : Fin 3, ‖epsAct (fun k => b k p) i j‖ ^ 2) ≤ sphereOneFormNormSq b p
    rw [sphereOneFormNormSq_eq_ordered_sum b p]
    exact actual_eps_squared_le (fun k => b k p) j
  have hi (i : Fin 3) : sphereXd i (b j) p =
      sphereNabla b p i j + epsAct (fun k => b k p) i j := by
    rw [sphereNabla, sub_add_cancel]
  have hX : (∑ i : Fin 3, ‖sphereXd i (b j) p‖ ^ 2) ≤
      2*(∑ i : Fin 3, ‖sphereNabla b p i j‖ ^ 2) + 2*(∑ i : Fin 3, ‖epsAct (fun k => b k p) i j‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hi i]
    rw [← mul_add]
    exact sq_norm_add_le_twice _ _
  change ‖b j p‖^2 + (∑ i : Fin 3, ‖sphereXd i (b j) p‖^2) ≤ 3*(D+B)
  linarith only [hf,hrow,he,hX,hD,hb]

private theorem actual_native_nabla_continuous (b : IntrinsicOneFormCoefficients)
    (hb : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (b i)) (i j : Fin 3) :
    Continuous (fun p => sphereNabla b p i j) := by
  apply (intrinsic_Xd_continuous (hb j) i).sub
  fin_cases i <;> fin_cases j <;> first
    | exact continuous_const
    | exact (hb _).continuous
    | exact (hb _).continuous.neg

private theorem native_nablaNormSq_continuous (b : IntrinsicOneFormCoefficients)
    (hb : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (b i)) :
    Continuous (sphereNablaNormSq b) := by
  have h : Continuous (fun p : S3 => ∑ i : Fin 3, ∑ j : Fin 3, ‖sphereNabla b p i j‖^2) :=
    continuous_finsetSum _ (fun i _ =>
      continuous_finsetSum _ (fun j _ => (actual_native_nabla_continuous b hb i j).norm.pow 2))
  exact h.congr (fun p => (the_same_native_round_gradient_norm_is_its_actual_ordered_sum b p).symm)

private theorem native_oneFormNormSq_continuous (b : IntrinsicOneFormCoefficients)
    (hb : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (b i)) :
    Continuous (sphereOneFormNormSq b) := by
  have h : Continuous (fun p : S3 => ∑ j : Fin 3, ‖b j p‖^2) :=
    continuous_finsetSum _ (fun j _ => (hb j).continuous.norm.pow 2)
  exact h.congr (fun p => (sphereOneFormNormSq_eq_ordered_sum b p).symm)

private theorem native_H1Density_continuous (b : IntrinsicOneFormCoefficients)
    (hb : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (b i)) :
    Continuous (nativeH1Density b) :=
  (native_nablaNormSq_continuous b hb).add (native_oneFormNormSq_continuous b hb)

private theorem native_integrable_of_continuous {f : S3 → ℝ} (hf : Continuous f) :
    Integrable f sphereSurfaceMeasure :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem the_same_native_smooth_one_form_has_its_actual_total_L4_energy_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b : IntrinsicOneFormCoefficients), (∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (b i)) →
        nativeOneFormL4Mass b ≤ C * nativeH1Energy b ^ 2 := by
  obtain ⟨K,hK,hSobo⟩ := the_same_native_smooth_scalar_coefficient_has_its_actual_L4_bound
  refine ⟨27*K,mul_pos (by norm_num) hK,?_⟩
  intro b hb
  have hH := native_integrable_of_continuous (native_H1Density_continuous b hb)
  have hEnergy : 0 ≤ nativeH1Energy b := integral_nonneg (nativeH1Density_nonnegative b)
  have hR (j : Fin 3) :
      (∫ p : S3, rawDirectionalEnergyDensity (b j) p ∂sphereSurfaceMeasure) ≤ 3 * nativeH1Energy b := by
    have hraw := native_integrable_of_continuous (rawDirectionalEnergyDensity_continuous (hb j))
    have h := integral_mono hraw (hH.const_mul 3) fun p =>
      actual_raw_coefficient_energy_is_controlled_by_covariant_energy b p j
    rwa [integral_const_mul] at h
  have hC (j : Fin 3) :
      (∫ p : S3, ‖b j p‖^4 ∂sphereSurfaceMeasure) ≤ 9*K * nativeH1Energy b^2 := by
    have hraw : 0 ≤ ∫ p : S3, rawDirectionalEnergyDensity (b j) p ∂sphereSurfaceMeasure :=
      integral_nonneg (rawDirectionalEnergyDensity_nonneg (b j))
    calc
      _ ≤ K * (∫ p : S3, rawDirectionalEnergyDensity (b j) p ∂sphereSurfaceMeasure)^2 :=
        hSobo (b j) (hb j)
      _ ≤ K * (3*nativeH1Energy b)^2 :=
        mul_le_mul_of_nonneg_left ((sq_le_sq₀ hraw (mul_nonneg (by norm_num) hEnergy)).2 (hR j)) hK.le
      _ = _ := by ring
  have hi (j : Fin 3) : Integrable (fun p : S3 => ‖b j p‖^4) sphereSurfaceMeasure :=
    native_integrable_of_continuous ((hb j).continuous.norm.pow 4)
  unfold nativeOneFormL4Mass
  simp only [nativeOneFormL4Density, Fin.sum_univ_three]
  have ha := integral_add ((hi 0).add (hi 1)) (hi 2)
  simp only [Pi.add_apply] at ha
  rw [ha, integral_add (hi 0) (hi 1)]
  linarith only [hC 0,hC 1,hC 2]


private theorem original_bracket_continuous_and_bounded :
    Continuous (fun z : V × V => bracket z.1 z.2) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ u v : V, ‖bracket u v‖ ≤ M * ‖u‖ * ‖v‖ := by
  obtain ⟨M,hM,h⟩ := bracket.isBoundedBilinearMap.bound
  exact ⟨bracket.isBoundedBilinearMap.continuous,M,hM.le,h⟩

private theorem native_bracket_density_bound (b : IntrinsicOneFormCoefficients) (p : S3)
    (M : ℝ) (hM : 0 ≤ M) (hBr : ∀ u v : V, ‖bracket u v‖ ≤ M * ‖u‖ * ‖v‖) :
    nativeBracketDensity b p ≤ (2*M^2+1) * nativeOneFormL4Density b p := by
  let S := nativeOneFormL4Density b p
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => pow_nonneg (norm_nonneg _) 4
  have hEach (i j : Fin 3) :
      ‖bracket (b i p) (b j p)‖^2 ≤ (M^2/2) * (‖b i p‖^4+‖b j p‖^4) := by
    have h := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ M*‖b i p‖*‖b j p‖)).2
      (hBr (b i p) (b j p))
    have hYoung : 2*(‖b i p‖^2)*(‖b j p‖^2) ≤ ‖b i p‖^4+‖b j p‖^4 := by
      nlinarith [sq_nonneg (‖b i p‖^2-‖b j p‖^2)]
    have hWeighted := mul_le_mul_of_nonneg_left hYoung (show 0 ≤ M^2/2 by positivity)
    nlinarith only [h,hWeighted]
  have hs : (∑ i : Fin 3, ∑ j : Fin 3, ‖bracket (b i p) (b j p)‖^2) ≤
      ∑ i : Fin 3, ∑ j : Fin 3, (M^2/2)*(‖b i p‖^4+‖b j p‖^4) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hEach i j
  calc
    nativeBracketDensity b p ≤
      (1/2:ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, (M^2/2)*(‖b i p‖^4+‖b j p‖^4) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = (3/2:ℝ)*M^2*S := by
      simp only [S, nativeOneFormL4Density, Fin.sum_univ_three]
      ring
    _ ≤ _ := by
      change (3/2:ℝ)*M^2*S ≤ (2*M^2+1)*S
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg M]) hS

private theorem native_exterior_bounded_by_curvature_and_bracket
    (b : IntrinsicOneFormCoefficients) (p : S3) :
    sphereExteriorNormSq b p ≤ 2*nativeNonlinearCurvatureDensity b p + 2*nativeBracketDensity b p := by
  rw [the_same_native_exterior_norm_is_half_its_actual_ordered_curvature_sum]
  have h (i j : Fin 3) :
      ‖sphereNabla b p i j - sphereNabla b p j i‖^2 ≤
        2*(‖nativeCurvature b p i j‖^2+‖bracket (b i p) (b j p)‖^2) := by
    have hEq : nativeCurvature b p i j - bracket (b i p) (b j p) =
        sphereNabla b p i j - sphereNabla b p j i := by rw [nativeCurvature, add_sub_cancel_right]
    rw [← hEq]
    exact sq_norm_sub_le_twice _ _
  have hSum := (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h i j)))
  calc
    _ ≤ (1/2:ℝ)*∑ i : Fin 3, ∑ j : Fin 3,
        2*(‖nativeCurvature b p i j‖^2+‖bracket (b i p) (b j p)‖^2) :=
      mul_le_mul_of_nonneg_left hSum (by norm_num)
    _ = _ := by
      let A := ∑ i : Fin 3, ∑ j : Fin 3, ‖nativeCurvature b p i j‖^2
      let B := ∑ i : Fin 3, ∑ j : Fin 3, ‖bracket (b i p) (b j p)‖^2
      have hAB : (∑ i : Fin 3, ∑ j : Fin 3,
          2*(‖nativeCurvature b p i j‖^2+‖bracket (b i p) (b j p)‖^2)) = 2*(A+B) := by
        simp only [A, B, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      change (1/2:ℝ)*(∑ i : Fin 3, ∑ j : Fin 3,
        2*(‖nativeCurvature b p i j‖^2+‖bracket (b i p) (b j p)‖^2)) = 2*((1/2:ℝ)*A)+2*((1/2:ℝ)*B)
      rw [hAB]
      ring

private theorem native_exteriorNormSq_continuous (b : IntrinsicOneFormCoefficients)
    (hb : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (b i)) :
    Continuous (sphereExteriorNormSq b) := by
  have h : Continuous (fun p : S3 => (1/2:ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
      ‖sphereNabla b p i j - sphereNabla b p j i‖^2) :=
    continuous_const.mul (continuous_finsetSum _ (fun i _ =>
      continuous_finsetSum _ (fun j _ =>
        ((actual_native_nabla_continuous b hb i j).sub (actual_native_nabla_continuous b hb j i)).norm.pow 2)))
  exact h.congr (fun p => (the_same_native_exterior_norm_is_half_its_actual_ordered_curvature_sum b p).symm)

private theorem native_L4Density_continuous (b : IntrinsicOneFormCoefficients)
    (hb : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (b i)) :
    Continuous (nativeOneFormL4Density b) :=
  continuous_finsetSum _ (fun i _ => (hb i).continuous.norm.pow 4)

private theorem native_actual_bracket_continuous
    (b : IntrinsicOneFormCoefficients)
    (hb : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (b i)) (i j : Fin 3) :
    Continuous (fun p : S3 => bracket (b i p) (b j p)) := by
  let input : S3 → V × V := fun p => (b i p, b j p)
  let op : V × V → V := fun z => bracket z.1 z.2
  have hIn : Continuous input := (hb i).continuous.prodMk (hb j).continuous
  have hOp : Continuous op := original_bracket_continuous_and_bounded.1
  change Continuous (op ∘ input)
  exact hOp.comp hIn

private theorem native_bracketDensity_continuous (b : IntrinsicOneFormCoefficients)
    (hb : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (b i)) :
    Continuous (nativeBracketDensity b) := by
  have hc := native_actual_bracket_continuous b hb
  exact continuous_const.mul (continuous_finsetSum _ (fun i _ =>
    continuous_finsetSum _ (fun j _ => (hc i j).norm.pow 2)))

private theorem native_curvatureDensity_continuous (b : IntrinsicOneFormCoefficients)
    (hb : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (b i)) :
    Continuous (nativeNonlinearCurvatureDensity b) := by
  have hc := native_actual_bracket_continuous b hb
  exact continuous_const.mul (continuous_finsetSum _ (fun i _ =>
    continuous_finsetSum _ (fun j _ =>
      (((actual_native_nabla_continuous b hb i j).sub (actual_native_nabla_continuous b hb j i)).add
        (hc i j)).norm.pow 2)))

private theorem same_coclosed_H1_energy_le_exterior
    (b : IntrinsicOneFormCoefficients) (hb : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (b i))
    (htrace : ∀ p : S3, ∑ i : Fin 3, sphereNabla b p i i = 0) :
    nativeH1Energy b ≤ ∫ p : S3, sphereExteriorNormSq b p ∂sphereSurfaceMeasure := by
  have hz (p : S3) : sphereCodifferential b p = 0 := by
    rw [the_same_native_intrinsic_codifferential_is_the_negative_round_trace b p, htrace p, neg_zero]
  unfold nativeH1Energy nativeH1Density
  rw [integral_add (native_integrable_of_continuous (native_nablaNormSq_continuous b hb))
    (native_integrable_of_continuous (native_oneFormNormSq_continuous b hb))]
  exact the_same_native_coclosed_smooth_one_form_has_its_actual_coercivity b hb hz

def ExpectedWholeB2749 : Prop :=
  ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
    ∀ (b : IntrinsicOneFormCoefficients), (∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (b i)) →
      nativeOneFormL4Mass b ≤ C * nativeH1Energy b ^ 2 ∧
      ((∀ p : S3, ∑ i : Fin 3, sphereNabla b p i i = 0) →
        nativeOneFormL4Mass b ≤ η →
        nativeH1Energy b ≤ 4 * (∫ p : S3, nativeNonlinearCurvatureDensity b p ∂sphereSurfaceMeasure))

/-- The true same-sphere compact Coulomb branch estimate. The branch premise is
the actual L⁴ mass (not an assumed H¹ bound); the right-hand side is the actual
nonabelian curvature. This does not manufacture a Coulomb gauge or assert
unconditional weak-gauge existence. -/
theorem the_same_native_smooth_small_coulomb_branch_has_its_actual_curvature_energy_estimate :
    ExpectedWholeB2749 := by
  obtain ⟨C,hC,hSobo⟩ := the_same_native_smooth_one_form_has_its_actual_total_L4_energy_bound
  obtain ⟨M,hM,hbr⟩ := original_bracket_continuous_and_bounded.2
  let N := 2*M^2+1
  let η : ℝ := 1/(16*(1+N^2)*(1+C))
  have hN : 0 ≤ N := by unfold N; positivity
  have hDen : 0 < 16*(1+N^2)*(1+C) := by positivity
  have hη : 0 < η := by unfold η; positivity
  refine ⟨C,η,hC,hη,?_⟩
  intro b hb
  have hS : nativeOneFormL4Mass b ≤ C*nativeH1Energy b^2 := hSobo b hb
  refine ⟨hS,?_⟩
  intro htrace hLsmall
  let H := nativeH1Energy b
  let L := nativeOneFormL4Mass b
  let F := ∫ p : S3, nativeNonlinearCurvatureDensity b p ∂sphereSurfaceMeasure
  let Q := ∫ p : S3, nativeBracketDensity b p ∂sphereSurfaceMeasure
  have hH : 0 ≤ H := integral_nonneg (nativeH1Density_nonnegative b)
  have hL : 0 ≤ L := integral_nonneg (fun p => Finset.sum_nonneg fun i _ => pow_nonneg (norm_nonneg _) 4)
  have hMProduct : N^2*C ≤ (1+N^2)*(1+C) := by
    nlinarith [sq_nonneg N,hC.le]
  have hCoef : N^2*η*C ≤ (1/16:ℝ) := by
    unfold η
    rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ hDen]
    nlinarith only [hMProduct]
  have hQ : Q ≤ N*L := by
    have hiQ := native_integrable_of_continuous (native_bracketDensity_continuous b hb)
    have hiL := native_integrable_of_continuous (native_L4Density_continuous b hb)
    have h := integral_mono hiQ (hiL.const_mul N) (fun p => native_bracket_density_bound b p M hM hbr)
    rw [integral_const_mul] at h
    exact h
  have hSquareL : L^2 ≤ η*(C*H^2) := by
    simpa only [pow_two] using mul_le_mul hLsmall hS hL (by positivity : 0 ≤ η)
  have hQuarter : N*L ≤ H/4 := by
    apply (sq_le_sq₀ (mul_nonneg hN hL) (by positivity : 0 ≤ H/4)).1
    calc
      (N*L)^2 = N^2*L^2 := by ring
      _ ≤ N^2*(η*(C*H^2)) := mul_le_mul_of_nonneg_left hSquareL (sq_nonneg _)
      _ = (N^2*η*C)*H^2 := by ring
      _ ≤ (1/16:ℝ)*H^2 := mul_le_mul_of_nonneg_right hCoef (sq_nonneg _)
      _ = (H/4)^2 := by ring
  have hD : (∫ p : S3, sphereExteriorNormSq b p ∂sphereSurfaceMeasure) ≤ 2*F+2*Q := by
    have hi := native_integrable_of_continuous (native_exteriorNormSq_continuous b hb)
    have hiF := (native_integrable_of_continuous (native_curvatureDensity_continuous b hb)).const_mul 2
    have hiQ := (native_integrable_of_continuous (native_bracketDensity_continuous b hb)).const_mul 2
    have hLin : Integrable (fun p : S3 => 2*nativeNonlinearCurvatureDensity b p +
        2*nativeBracketDensity b p) sphereSurfaceMeasure := hiF.add hiQ
    have h := integral_mono hi hLin (native_exterior_bounded_by_curvature_and_bracket b)
    rw [integral_add hiF hiQ, integral_const_mul, integral_const_mul] at h
    exact h
  have hE := same_coclosed_H1_energy_le_exterior b hb htrace
  change H ≤ 4*F
  have h2 : H ≤ 2*F+2*Q := hE.trans hD
  linarith only [h2,hQ,hQuarter]

end KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate
