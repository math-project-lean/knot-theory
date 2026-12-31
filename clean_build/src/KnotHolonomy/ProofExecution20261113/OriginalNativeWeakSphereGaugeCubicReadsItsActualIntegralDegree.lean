import KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereWeakCoulombHasItsActualPolynomialApproximation
import KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree
import KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Integral
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open Set Filter MeasureTheory Metric Matrix Manifold DifferentialGeometry.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SphereIntegration (sphereSurfaceMeasure radialDirection
  radialDirection_pos_smul radialDirection_coe_of_ne_zero)
open scoped BigOperators InnerProductSpace ContDiff Manifold ENNReal NNReal unitInterval
  Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeWeakSphereGaugeCubicReadsItsActualIntegralDegree

local notation "actualEncodeQ" => _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ
local notation "actualReadQ" => _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.readQ
local notation "actualAtPhysical" => _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.atPhysical
local notation "actualGaugeRead" => _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.gaugeRead
local notation "actualRawCube" => _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.rawCube
local notation "actualNativeDensity" => _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.nativeDensity
local notation "nativeBasis" => _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.b
local notation "nativeX" => OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.X
local notation "E4" => S4StereographicMetric.E4
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "nativeSigma" => (sphereSurfaceMeasure : Measure S3)
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
local instance : CompactSpace S3 :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E4) 1)

open private rawKernel rawKernel_smooth_right mass mass_pos normalizedKernel
  normalizedKernel_nonneg normalizedKernel_continuous normalizedKernel_integrable_right normalizedKernel_row_mass
  normalizedKernel_column_mass weight_smul_integrable weighted_product_integrable
  normWeight_integrable normalizedKernel_tail_bound ratio_tendsto_zero fixedPoint
  kernel_mirror coord coord_contDiff coord_read_inner from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereWeakCoulombHasItsActualPolynomialApproximation
open private native_unit_norm native_X_orthogonal sphereCurveAmbient sphereCurveAmbient_zero
  sphereCurveAmbient_deriv Xd_integral_zero from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity

/-- Weak first derivatives of the physical quaternion representative, in the
original ordered round fields and tested with the actual spherical measure. -/
def HasOriginalNativeGaugeRows (F : S3 → E4) (D : Fin 3 → S3 → E4) : Prop :=
  ∀ (i : Fin 3) (φ : E4 → ℝ), ContDiff ℝ ∞ φ →
    (∫ p : S3, φ p • D i p ∂nativeSigma) =
      -(∫ p : S3, fderiv ℝ φ (p : E4) (nativeX i p) • F p ∂nativeSigma)

/-- The original physical ambient columns read the three weak tangent rows.
The inverse r undoes the original sphere pullback. -/
def nativeUnscaledColumn (D : Fin 3 → S3 → E4) (p : S3) (j : Fin 4) : E4 :=
  ∑ i : Fin 3, ⟪nativeBasis j, nativeX i p⟫_ℝ • D i p

def nativeWeakTheta (center : E4) (r : ℝ) (g : E4 → Mat)
    (D : Fin 3 → S3 → E4) (p : S3) (j : Fin 4) : Mat :=
  (g (actualAtPhysical center r p)).conjTranspose *
    (r⁻¹ • actualEncodeQ (nativeUnscaledColumn D p j))

/-- The same normalized outward CS cubic read as B2737, with only the
derivative columns replaced by the exact weak tangent read. -/
def nativeWeakDensity (center : E4) (r : ℝ) (g : E4 → Mat)
    (D : Fin 3 → S3 → E4) (p : S3) : ℝ :=
  let T := nativeWeakTheta center r g D p
  let cubic := fun i j k => (1 / 3 : ℂ) * actualRawCube T i j k
  let flux := (![cubic 1 2 3, -cubic 0 2 3, cubic 0 1 3, -cubic 0 1 2] : Fin 4 → ℂ)
  r ^ 3 * (∑ i, (p : E4) i * (flux i).re) / (8 * Real.pi ^ 2)

def ExpectedWholeB2767 : Prop :=
  ∀ (center : E4) (r : ℝ) (g : E4 → Mat) (D : Fin 3 → S3 → E4),
  0 < r →
  ContinuousOn g ((actualAtPhysical center r) '' (Metric.sphere (0 : E4) 1)) →
  (∀ p : S3, g (actualAtPhysical center r p) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
  (∀ i, MemLp (D i) 3 nativeSigma) →
  HasOriginalNativeGaugeRows (fun p => actualGaugeRead center r g p) D →
  let d := nativeWeakDensity center r g D
  let H := integralSingularHomology 3 S3
  ∃ (f : C(S3,S3)) (G : ℕ → E4 → Mat) (O : ℕ → Set E4) (fₙ : ℕ → C(S3,S3)),
    (∀ p : S3, (f p : E4) = actualGaugeRead center r g p) ∧
    (∀ n, IsOpen (O n) ∧ (∀ p : S3, actualAtPhysical center r p ∈ O n) ∧
      ContDiffOn ℝ ∞ (G n) (O n) ∧
      (∀ x ∈ O n, G n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ p : S3, (fₙ n p : E4) = actualGaugeRead center r (G n) p) ∧ f.Homotopic (fₙ n)) ∧
    TendstoUniformly (fun (n : ℕ) (p : S3) => actualGaugeRead center r (G n) p)
      (fun p : S3 => actualGaugeRead center r g p) atTop ∧
    (∀ i, Tendsto (fun n => eLpNorm
      (fun p : S3 => fderiv ℝ (actualGaugeRead center r (G n)) (p : E4) (nativeX i p) - D i p) 3 nativeSigma)
      atTop (𝓝 0)) ∧
    Integrable d nativeSigma ∧
    Tendsto (fun n => eLpNorm
      (fun p : S3 => actualNativeDensity center r (G n) (fun x => (G n x).conjTranspose) p - d p) 1 nativeSigma)
      atTop (𝓝 0) ∧
    ∃! k : ℤ, integralSingularHomologyMap 3 f = k • (LinearMap.id : H →ₗ[ℤ] H) ∧
      (∫ p : S3, d p ∂nativeSigma) = -(k : ℝ)

/-- This is the very scalar kernel of B2754, now allowed to carry the
original four quaternion coordinates (rather than the adjoint coefficients). -/
private def averageOnNativeSphere {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : ℕ) (f : S3 → Y) (p : S3) : Y :=
  ∫ q : S3, normalizedKernel n p q • f q ∂nativeSigma

private def ambientPolynomial {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : ℕ) (f : S3 → Y) (x : E4) : Y :=
  ∫ q : S3, rawKernel n x q • f q ∂nativeSigma

private theorem averageOnNativeSphere_eq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : ℕ) (f : S3 → Y) (p : S3) :
    averageOnNativeSphere n f p = (mass n)⁻¹ • ambientPolynomial n f p := by
  simp only [averageOnNativeSphere, normalizedKernel, mul_smul, integral_smul, ambientPolynomial]


open private lintegral_norm_power_eq_lp_power from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate
local notation "nativeTangentCurve" => _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.sphereTangentCurve

section NativeKernelAmbient

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
private theorem ambientPolynomial_zero (f : S3 → Y) :
    ambientPolynomial 0 f = fun _ : E4 => ∫ q : S3, f q ∂nativeSigma := by
  funext x
  simp [ambientPolynomial, rawKernel]

omit [CompleteSpace Y] in
private theorem coord_weighted_integrable {f : S3 → Y} (hf : Integrable f nativeSigma) (i : Fin 4) :
    Integrable (fun q : S3 => coord i (q:E4) • f q) nativeSigma :=
  weight_smul_integrable hf ((coord_contDiff i).continuous.comp continuous_subtype_val)

omit [CompleteSpace Y] in
private theorem ambientPolynomial_integrable {f : S3 → Y} (hf : Integrable f nativeSigma) (n : ℕ) (x : E4) :
    Integrable (fun q : S3 => rawKernel n x q • f q) nativeSigma :=
  weight_smul_integrable hf ((rawKernel_smooth_right n x).continuous.comp continuous_subtype_val)

omit [CompleteSpace Y] in
private theorem ambientPolynomial_succ (n : ℕ) {f : S3 → Y} (hf : Integrable f nativeSigma) (x : E4) :
    ambientPolynomial (n+1) f x = ambientPolynomial n f x +
      ∑ i : Fin 4, coord i x • ambientPolynomial n (fun q : S3 => coord i (q:E4) • f q) x := by
  let G := fun q : S3 => rawKernel n x q • f q
  let H := fun (i : Fin 4) (q : S3) => coord i x • (rawKernel n x q • (coord i (q:E4) • f q))
  have hG : Integrable G nativeSigma := ambientPolynomial_integrable hf n x
  have hH (i : Fin 4) : Integrable (H i) nativeSigma :=
    Integrable.fun_smul (coord i x) (ambientPolynomial_integrable (coord_weighted_integrable hf i) n x)
  have he (q : S3) : rawKernel (n+1) x q • f q = G q + ∑ i : Fin 4, H i q := by
    have hraw : rawKernel (n+1) x q = rawKernel n x q * (1 + ∑ i : Fin 4, coord i x*coord i (q:E4)) := by
      calc
        _ = rawKernel n x q * (1+⟪x,(q:E4)⟫_ℝ) := by simp only [rawKernel, pow_succ]
        _ = _ := congrArg (fun t : ℝ => rawKernel n x q * (1+t)) (coord_read_inner x q)
    rw [hraw, mul_add, mul_one, add_smul, Finset.mul_sum, Finset.sum_smul]
    change G q + _ = G q + _
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp only [H, smul_smul]
    congr 1
    ring
  unfold ambientPolynomial
  simp_rw [he]
  rw [integral_add hG (integrable_finsetSum _ fun i _ => hH i), integral_finsetSum _ fun i _ => hH i]
  simp_rw [H, integral_smul]
  rfl

omit [CompleteSpace Y] in
private theorem ambientPolynomial_contDiff (n : ℕ) {f : S3 → Y} (hf : Integrable f nativeSigma) :
    ContDiff ℝ ∞ (ambientPolynomial n f) := by
  induction n generalizing f with
  | zero =>
    rw [ambientPolynomial_zero]
    exact contDiff_const
  | succ n ih =>
    have hi (i : Fin 4) : ContDiff ℝ ∞ (fun x : E4 =>
        coord i x • ambientPolynomial n (fun q : S3 => coord i (q:E4) • f q) x) :=
      (coord_contDiff i).smul (ih (coord_weighted_integrable hf i))
    have hsum : ContDiff ℝ ∞ (fun x : E4 =>
        ∑ i : Fin 4, coord i x • ambientPolynomial n (fun q : S3 => coord i (q:E4) • f q) x) := by
      simpa only [Fin.sum_univ_four, add_assoc] using (((hi 0).add (hi 1)).add (hi 2)).add (hi 3)
    have eq : ambientPolynomial (n+1) f = fun x : E4 => ambientPolynomial n f x +
        ∑ i : Fin 4, coord i x • ambientPolynomial n (fun q : S3 => coord i (q:E4) • f q) x :=
      funext (ambientPolynomial_succ n hf)
    rw [eq]
    exact (ih hf).add hsum

omit [CompleteSpace Y] in
private theorem ambientPolynomial_weak_test_read (n : ℕ) {f : S3 → Y} (hf : Integrable f nativeSigma)
    (p : S3) (i : Fin 3) :
    fderiv ℝ (fun x => (mass n)⁻¹ • ambientPolynomial n f x) (p : E4) (nativeX i p) =
      (mass n)⁻¹ • (-(∫ q : S3, fderiv ℝ (rawKernel n p) (q:E4) (nativeX i q) • f q ∂nativeSigma)) := by
  let R : ℝ × E4 → E4 := fun z => Real.cos (-z.1) • z.2 + Real.sin (-z.1) • nativeX i z.2
  let H : ℝ × E4 → ℝ := (rawKernel n p) ∘ R
  let W (t : ℝ) (q : S3) := H (t, (q:E4))
  let D (t : ℝ) (q : S3) := fderiv ℝ H (t, (q:E4)) ((1:ℝ),(0:E4))
  have hR : ContDiff ℝ ∞ R :=
    ((Real.contDiff_cos.comp contDiff_fst.neg).smul contDiff_snd).add
      ((Real.contDiff_sin.comp contDiff_fst.neg).smul ((nativeX i).contDiff.comp contDiff_snd))
  have hH : ContDiff ℝ ∞ H := (rawKernel_smooth_right n p).comp hR
  have hW (t : ℝ) : Continuous (W t) := hH.continuous.comp (continuous_const.prodMk continuous_subtype_val)
  have hD : Continuous (fun z : ℝ × S3 => D z.1 z.2) :=
    (((hH.fderiv_right (m := ∞) (by simp)).continuous).clm_apply continuous_const).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hWt (t : ℝ) (q : S3) :
      HasDerivAt (fun s : ℝ => W s q) (D t q) t := by
    have hp : HasDerivAt (fun s : ℝ => (s,(q:E4))) ((1:ℝ),(0:E4)) t :=
      HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t (q:E4))
    exact ((hH.differentiable (by simp) (t,(q:E4))).hasFDerivAt).comp_hasDerivAt t hp
  have hS : Icc (-1:ℝ) 1 ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_univ (X := S3))).bddAbove_image hD.norm.continuousOn
  have hBound : ∀ᵐ q : S3 ∂nativeSigma, ∀ t ∈ Icc (-1:ℝ) 1, ‖D t q • f q‖ ≤ C * ‖f q‖ := by
    filter_upwards [] with q
    intro t ht
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC ⟨(t,q),⟨ht,mem_univ _⟩,rfl⟩) (norm_nonneg _)
  have hMeas (t : ℝ) : AEStronglyMeasurable (fun q => W t q • f q) nativeSigma :=
    (hW t).aestronglyMeasurable.smul hf.aestronglyMeasurable
  have hDMeas : AEStronglyMeasurable (fun q : S3 => D 0 q • f q) nativeSigma :=
    (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.smul hf.aestronglyMeasurable
  have hUnder := hasDerivAt_integral_of_dominated_loc_of_deriv_le hS
    (Filter.Eventually.of_forall hMeas) (weight_smul_integrable hf (hW 0)) hDMeas
    hBound (hf.norm.const_mul C)
    (Filter.Eventually.of_forall (fun q t _ => (hWt t q).smul_const (f q)))
  have hD0 (q : S3) :
      D 0 q = -(fderiv ℝ (rawKernel n p) (q:E4) (nativeX i q)) := by
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (-t) • (q:E4)) (0:E4) 0 := by
      simpa only [Real.cos_neg, Real.sin_zero, neg_zero, zero_smul] using
        ((Real.hasDerivAt_cos (0:ℝ)).smul_const (q:E4))
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (-t) • nativeX i q) (-(nativeX i q)) 0 := by
      have he : (fun t : ℝ => Real.sin (-t) • nativeX i q) = -(fun t : ℝ => Real.sin t • nativeX i q) := by
        funext t
        change Real.sin (-t) • nativeX i q = -(Real.sin t • nativeX i q)
        rw [Real.sin_neg, neg_smul]
      rw [he]
      simpa only [Real.cos_zero,one_smul] using (((Real.hasDerivAt_sin (0:ℝ)).smul_const (nativeX i q)).neg)
    have hc : HasDerivAt (fun t : ℝ => sphereCurveAmbient q i (-t)) (-(nativeX i q)) 0 := by
      change HasDerivAt ((fun t : ℝ => Real.cos (-t) • (q:E4)) +
        (fun t : ℝ => Real.sin (-t) • nativeX i q)) (-(nativeX i q)) 0
      simpa only [zero_add] using hcos.add hsin
    have hφ := ((rawKernel_smooth_right n (p:E4)).differentiable (by simp) (q:E4)).hasFDerivAt
    have ht := hφ.comp_hasDerivAt_of_eq 0 hc (by simp only [neg_zero, sphereCurveAmbient_zero])
    rw [map_neg] at ht
    exact (hWt 0 q).unique ht
  have he : (fun t : ℝ => averageOnNativeSphere n f (nativeTangentCurve p i t)) =
      fun t : ℝ => (mass n)⁻¹ • ∫ q : S3, W t q • f q ∂nativeSigma := by
    funext t
    rw [averageOnNativeSphere_eq]
    unfold ambientPolynomial
    congr 1
    apply integral_congr_ae
    filter_upwards [] with q
    change rawKernel n (sphereCurveAmbient p i t) q • f q =
      rawKernel n p (sphereCurveAmbient q i (-t)) • f q
    rw [kernel_mirror]
  have hSmooth := (ambientPolynomial_contDiff n hf).const_smul ((mass n)⁻¹)
  have hDer := (hSmooth.differentiable (by simp) (p : E4)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (sphereCurveAmbient_deriv p i) (sphereCurveAmbient_zero p i).symm
  have hComp : (fun t : ℝ => averageOnNativeSphere n f (nativeTangentCurve p i t)) =
      (fun x => (mass n)⁻¹ • ambientPolynomial n f x) ∘ sphereCurveAmbient p i := by
    funext t
    exact averageOnNativeSphere_eq n f (nativeTangentCurve p i t)
  rw [← hDer.deriv, ← hComp, he]
  change deriv ((mass n)⁻¹ • fun t : ℝ => ∫ q : S3, W t q • f q ∂nativeSigma) 0 = _
  rw [(hUnder.2.const_smul ((mass n)⁻¹)).deriv]
  simp only [hD0, neg_smul, integral_neg]

end NativeKernelAmbient

private theorem ambientPolynomial_has_exact_gauge_rows (n : ℕ) {F : S3 → E4}
    {D : Fin 3 → S3 → E4} (hF : Integrable F nativeSigma) (h : HasOriginalNativeGaugeRows F D)
    (p : S3) (i : Fin 3) :
    fderiv ℝ (fun x => (mass n)⁻¹ • ambientPolynomial n F x) (p : E4) (nativeX i p) =
      averageOnNativeSphere n (D i) p := by
  rw [ambientPolynomial_weak_test_read n hF p i, averageOnNativeSphere_eq]
  rw [← h i (rawKernel n p) (rawKernel_smooth_right n p)]
  rfl

section NativeKernelNorms

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private def StrongNativeConvergence (r : ℝ≥0∞) (f : ℕ → S3 → Y) (g : S3 → Y) : Prop :=
  Tendsto (fun n => eLpNorm (fun p => f n p - g p) r nativeSigma) atTop (𝓝 0)

omit [CompleteSpace Y] in
private theorem averageOnNativeSphere_continuous (n : ℕ) {f : S3 → Y} (hf : Integrable f nativeSigma) :
    Continuous (averageOnNativeSphere n f) := by
  have h : Continuous (fun x : E4 => (mass n)⁻¹ • ambientPolynomial n f x) :=
    ((ambientPolynomial_contDiff n hf).const_smul _).continuous
  have he : averageOnNativeSphere n f =
      ((fun x : E4 => (mass n)⁻¹ • ambientPolynomial n f x) ∘ (Subtype.val : S3 → E4)) :=
    funext (averageOnNativeSphere_eq n f)
  rw [he]
  exact h.comp continuous_subtype_val

omit [CompleteSpace Y] in
private theorem averageOnNativeSphere_sub (n : ℕ) {f g : S3 → Y} (hf : Integrable f nativeSigma) (hg : Integrable g nativeSigma) :
    averageOnNativeSphere n (fun p => f p - g p) = fun p => averageOnNativeSphere n f p - averageOnNativeSphere n g p := by
  funext p
  have hw : Continuous (fun q : S3 => normalizedKernel n p q) :=
    (normalizedKernel_continuous n).comp (continuous_const.prodMk continuous_id)
  unfold averageOnNativeSphere
  simp_rw [smul_sub]
  rw [integral_sub (weight_smul_integrable hf hw) (weight_smul_integrable hg hw)]

private theorem averageOnNativeSphere_uniform {g : S3 → Y} (hg : Continuous g) :
    TendstoUniformly (fun n : ℕ => averageOnNativeSphere n g) g atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hi : Integrable g nativeSigma := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨d,hd,hclose⟩ := Metric.uniformContinuous_iff.mp
    ((HasCompactSupport.of_compactSpace g).uniformContinuous_of_continuous hg) (ε/2) (half_pos hε)
  let δ := min d (1/2:ℝ)
  have hδ : 0 < δ := lt_min hd (by norm_num)
  have hδ' : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image hg.norm.continuousOn
  have hMp (p : S3) : ‖g p‖ ≤ M := hM ⟨p,mem_univ _,rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg (g fixedPoint)).trans (hMp fixedPoint)
  have hDel : 0 < (ε/2)/(2*M+1) := div_pos (half_pos hε) (by positivity)
  filter_upwards [(ratio_tendsto_zero δ hδ hδ').eventually (gt_mem_nhds hDel)] with n hn p
  let w (q : S3) := normalizedKernel n p q
  let U := (Metric.ball p δ)ᶜ
  have hUm : MeasurableSet U := measurableSet_ball.compl
  have hw : Continuous w := (normalizedKernel_continuous n).comp (continuous_const.prodMk continuous_id)
  have hwi := normalizedKernel_integrable_right n p
  have hDiff : Integrable (fun q : S3 => g q - g p) nativeSigma := hi.sub (integrable_const _)
  have hIn := weight_smul_integrable hDiff hw
  have hA : averageOnNativeSphere n g p - g p = ∫ q : S3, w q • (g q - g p) ∂nativeSigma := by
    simp_rw [smul_sub]
    rw [integral_sub (weight_smul_integrable hi hw) (weight_smul_integrable (integrable_const _) hw)]
    rw [integral_smul_const, show (∫ q : S3, w q ∂nativeSigma)=1 from normalizedKernel_row_mass n p, one_smul]
    rfl
  have hbound (q : S3) : ‖w q • (g q-g p)‖ ≤ (ε/2)*w q + (2*M)*(U.indicator w) q := by
    have hw0 := normalizedKernel_nonneg n p q
    rw [norm_smul, Real.norm_of_nonneg hw0]
    by_cases hq : q ∈ U
    · rw [Set.indicator_of_mem hq]
      have hn : ‖g q - g p‖ ≤ 2*M := (norm_sub_le _ _).trans (by nlinarith [hMp p,hMp q])
      linarith only [mul_le_mul_of_nonneg_left hn hw0, mul_nonneg (half_pos hε).le hw0]
    · rw [Set.indicator_of_notMem hq, mul_zero, add_zero, mul_comm (ε/2)]
      have hq' : q ∈ Metric.ball p δ := by simpa [U] using hq
      have hd' : dist q p < d := (Metric.mem_ball.mp hq').trans_le (min_le_left _ _)
      exact mul_le_mul_of_nonneg_left (by
        rw [← dist_eq_norm]
        exact (hclose hd').le) hw0
  have hint := (hwi.const_mul (ε/2)).add ((hwi.indicator hUm).const_mul (2*M))
  have hTail : (∫ q in U, w q ∂nativeSigma) < (ε/2)/(2*M+1) :=
    (normalizedKernel_tail_bound n hδ hδ' p).trans_lt hn
  have hTail0 : 0 ≤ ∫ q in U, w q ∂nativeSigma := integral_nonneg (normalizedKernel_nonneg n p)
  rw [dist_comm, dist_eq_norm, hA]
  calc
    _ ≤ ∫ q : S3, ‖w q • (g q-g p)‖ ∂nativeSigma := norm_integral_le_integral_norm _
    _ ≤ ∫ q : S3, (ε/2)*w q + (2*M)*(U.indicator w) q ∂nativeSigma :=
      integral_mono hIn.norm hint hbound
    _ = (ε/2)+(2*M)*(∫ q in U, w q ∂nativeSigma) := by
      rw [integral_add (hwi.const_mul _) ((hwi.indicator hUm).const_mul _),
        integral_const_mul, integral_const_mul, integral_indicator hUm,
        show (∫ q : S3, w q ∂nativeSigma)=1 from normalizedKernel_row_mass n p, mul_one]
    _ < ε := by
      have hh := (lt_div_iff₀ (show 0 < 2*M+1 by positivity)).1 hTail
      nlinarith only [hh,hTail0]

omit [NormedSpace ℝ Y] [CompleteSpace Y] in
private theorem Lp_dist_eq_toReal {g f : S3 → Y} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hg : MemLp g r nativeSigma) (hf : MemLp f r nativeSigma) :
    dist (hg.toLp g) (hf.toLp f) = (eLpNorm (fun p => g p-f p) r nativeSigma).toReal := by
  rw [Lp.dist_def]
  congr 1
  exact eLpNorm_congr_ae (hg.coeFn_toLp.sub hf.coeFn_toLp)

omit [NormedSpace ℝ Y] [CompleteSpace Y] in
private theorem normPower_integrable {f : S3 → Y} (k : ℕ) (hk : k ≠ 0)
    (hf : MemLp f (k : ℝ≥0∞) nativeSigma) : Integrable (fun p => ‖f p‖^k) nativeSigma := by
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk
  have hi := (memLp_one_iff_integrable).1 (hf.norm_rpow hk0 (by simp))
  simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using hi

omit [NormedSpace ℝ Y] [CompleteSpace Y] in
private theorem eLpNorm_power_eq_real_integral {f : S3 → Y} (k : ℕ) (hk : k ≠ 0)
    (hf : MemLp f (k : ℝ≥0∞) nativeSigma) :
    eLpNorm f (k : ℝ≥0∞) nativeSigma ^ k = ENNReal.ofReal (∫ p : S3, ‖f p‖^k ∂nativeSigma) := by
  rw [ofReal_integral_eq_lintegral_ofReal (normPower_integrable k hk hf)
    (Filter.Eventually.of_forall (fun _ => by positivity))]
  exact (lintegral_norm_power_eq_lp_power hf.aestronglyMeasurable k hk).symm

omit [CompleteSpace Y] in
private theorem average_norm_cube_pointwise_le (n : ℕ) {f : S3 → Y}
    (hf : MemLp f (3:ℝ≥0∞) nativeSigma) (p : S3) :
    ‖averageOnNativeSphere n f p‖ ^ 3 ≤ ∫ q : S3, normalizedKernel n p q * ‖f q‖ ^ 3 ∂nativeSigma := by
  let w (q : S3) := normalizedKernel n p q
  let a (q : S3) := ‖f q‖
  let m := ∫ q : S3, w q * a q ∂nativeSigma
  have hi : Integrable f nativeSigma := hf.integrable (by norm_num)
  have hm0 : 0 ≤ m := integral_nonneg fun q =>
    mul_nonneg (normalizedKernel_nonneg n p q) (norm_nonneg _)
  have hA : ‖averageOnNativeSphere n f p‖ ≤ m := by
    calc
      _ ≤ ∫ q : S3, ‖w q • f q‖ ∂nativeSigma := norm_integral_le_integral_norm _
      _ = m := by
        apply integral_congr_ae
        filter_upwards [] with q
        rw [norm_smul, Real.norm_of_nonneg (normalizedKernel_nonneg n p q)]
  have hW3 : Integrable (fun q : S3 => w q * a q ^ 3) nativeSigma :=
    normWeight_integrable (normPower_integrable 3 (by decide) (by simpa using hf)) n p
  have hW1 : Integrable (fun q : S3 => w q * a q) nativeSigma :=
    normWeight_integrable hi.norm n p
  have hW0 : Integrable w nativeSigma := normalizedKernel_integrable_right n p
  have hPos (q : S3) :
      0 ≤ w q * a q ^ 3 - (3*m^2) * (w q * a q) + (2*m^3) * w q := by
    calc
      0 ≤ w q * ((a q-m)^2 * (a q+2*m)) :=
        mul_nonneg (normalizedKernel_nonneg n p q)
          (mul_nonneg (sq_nonneg _) (add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) hm0)))
      _ = _ := by ring
  have hI : 0 ≤ (∫ q : S3, w q * a q ^ 3 - (3*m^2) * (w q * a q) +
      (2*m^3) * w q ∂nativeSigma) := integral_nonneg hPos
  let P₃ (q : S3) := w q * a q ^ 3
  let P₁ (q : S3) := (3*m^2) * (w q * a q)
  let P₀ (q : S3) := (2*m^3) * w q
  have hP₃ : Integrable P₃ nativeSigma := hW3
  have hP₁ : Integrable P₁ nativeSigma := hW1.const_mul _
  have hP₀ : Integrable P₀ nativeSigma := hW0.const_mul _
  change 0 ≤ (∫ q : S3, (P₃-P₁) q + P₀ q ∂nativeSigma) at hI
  rw [integral_add (hP₃.sub hP₁) hP₀] at hI
  change 0 ≤ (∫ q : S3, P₃ q - P₁ q ∂nativeSigma) + (∫ q : S3, P₀ q ∂nativeSigma) at hI
  rw [integral_sub hP₃ hP₁] at hI
  simp only [P₃, P₁, P₀, integral_const_mul,
      show (∫ q : S3, w q ∂nativeSigma) = 1 from normalizedKernel_row_mass n p] at hI
  change 0 ≤ (∫ q : S3, w q * a q ^ 3 ∂nativeSigma) - (3 * m ^ 2) * m + 2 * m ^ 3 * 1 at hI
  exact (pow_le_pow_left₀ (norm_nonneg _) hA 3).trans (by nlinarith only [hI])

omit [CompleteSpace Y] in
private theorem averageOnNativeSphere_L3Contractive (n : ℕ) {f : S3 → Y} (hf : MemLp f (3:ℝ≥0∞) nativeSigma) :
    MemLp (averageOnNativeSphere n f) 3 nativeSigma ∧ eLpNorm (averageOnNativeSphere n f) 3 nativeSigma ≤ eLpNorm f 3 nativeSigma := by
  have hC : Continuous (averageOnNativeSphere n f) := averageOnNativeSphere_continuous n (hf.integrable (by norm_num))
  have ha : MemLp (averageOnNativeSphere n f) (3:ℝ≥0∞) nativeSigma := by
    let _ : Fact (1 ≤ (3:ℝ≥0∞)) := ⟨by norm_num⟩
    exact ContinuousMap.memLp nativeSigma ℝ (⟨averageOnNativeSphere n f,hC⟩ : C(S3,Y))
  refine ⟨ha, ?_⟩
  let G (p q : S3) := normalizedKernel n p q * ‖f q‖^3
  have hSq := normPower_integrable 3 (by decide) hf
  have hG : Integrable (Function.uncurry G) (Measure.prod nativeSigma nativeSigma) := weighted_product_integrable n hSq
  have hM := integral_mono (normPower_integrable 3 (by decide) ha) hG.integral_prod_left
    (average_norm_cube_pointwise_le n hf)
  have hBound : (∫ p : S3, ‖averageOnNativeSphere n f p‖^3 ∂nativeSigma) ≤ ∫ q : S3, ‖f q‖^3 ∂nativeSigma := by
    calc
      _ ≤ ∫ p : S3, ∫ q : S3, G p q ∂nativeSigma ∂nativeSigma := hM
      _ = ∫ q : S3, ∫ p : S3, G p q ∂nativeSigma ∂nativeSigma := integral_integral_swap hG
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with q
        simp_rw [G]
        rw [integral_mul_const, normalizedKernel_column_mass, one_mul]
  have hcast : ((3:ℕ):ℝ≥0∞) = (3:ℝ≥0∞) := by norm_num
  have hAeq := eLpNorm_power_eq_real_integral 3 (by decide)
    (show MemLp (averageOnNativeSphere n f) ((3:ℕ):ℝ≥0∞) nativeSigma by rwa [hcast])
  have hFeq := eLpNorm_power_eq_real_integral 3 (by decide)
    (show MemLp f ((3:ℕ):ℝ≥0∞) nativeSigma by rwa [hcast])
  rw [hcast] at hAeq hFeq
  have hp : eLpNorm (averageOnNativeSphere n f) 3 nativeSigma ^ 3 ≤ eLpNorm f 3 nativeSigma ^ 3 := by
    rw [hAeq, hFeq]
    exact ENNReal.ofReal_le_ofReal hBound
  have hp' := ENNReal.toReal_mono (ENNReal.pow_ne_top hf.eLpNorm_ne_top) hp
  rw [ENNReal.toReal_pow, ENNReal.toReal_pow] at hp'
  have hreal := (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg (by decide : 3 ≠ 0)).1 hp'
  exact (ENNReal.toReal_le_toReal ha.eLpNorm_ne_top hf.eLpNorm_ne_top).1 hreal


private theorem averageOnNativeSphere_strong_L3_of_continuous {g : S3 → Y} (hg : Continuous g) :
    StrongNativeConvergence 3 (fun n => averageOnNativeSphere n g) g := by
  let S : ℝ≥0∞ := nativeSigma univ ^ (1/(3:ℝ))
  have hS : S ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top nativeSigma univ)).ne
  let _ : Fact (1 ≤ (3:ℝ≥0∞)) := ⟨by norm_num⟩
  have hMem : MemLp g (3:ℝ≥0∞) nativeSigma := ContinuousMap.memLp nativeSigma ℝ (⟨g,hg⟩ : C(S3,Y))
  have hA (n : ℕ) := (averageOnNativeSphere_L3Contractive n hMem).1
  refine ENNReal.tendsto_nhds_zero.2 (fun ε hε => ?_)
  by_cases hεt : ε = ⊤
  · rw [hεt]
    exact Filter.Eventually.of_forall (fun _ => le_top)
  · have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    let δ := ε.toReal / (S.toReal+1)
    have hδ : 0 < δ := div_pos hεr (by positivity)
    filter_upwards [Metric.tendstoUniformly_iff.mp (averageOnNativeSphere_uniform hg) δ hδ] with n hn
    have hd p : ‖averageOnNativeSphere n g p-g p‖ ≤ δ := by
      have hh := hn p
      rw [dist_comm, dist_eq_norm] at hh
      exact hh.le
    have hEst : eLpNorm (fun p => averageOnNativeSphere n g p-g p) (3:ℝ≥0∞) nativeSigma ≤ S*ENNReal.ofReal δ := by
      change eLpNorm (averageOnNativeSphere n g - g) (3:ℝ≥0∞) nativeSigma ≤ _
      simpa only [S, ENNReal.toReal_ofNat, one_div] using
        eLpNorm_le_of_ae_bound (μ:=nativeSigma) (p:=3) ((hA n).sub hMem).aestronglyMeasurable
          (Filter.Eventually.of_forall hd)
    refine hEst.trans ((ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hS ENNReal.ofReal_ne_top) hεt).1 ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le]
    have he : (S.toReal+1)*δ = ε.toReal := by
      dsimp [δ]
      field_simp [show S.toReal+1 ≠ 0 by positivity]
    nlinarith [hδ.le]

private theorem averageOnNativeSphere_strong_L3 {f : S3 → Y} (hf : MemLp f (3:ℝ≥0∞) nativeSigma) :
    StrongNativeConvergence 3 (fun n => averageOnNativeSphere n f) f := by
  let _ : Fact (1 ≤ (3:ℝ≥0∞)) := ⟨by norm_num⟩
  have hA (n : ℕ) := (averageOnNativeSphere_L3Contractive n hf).1
  refine ENNReal.tendsto_nhds_zero.2 (fun ε hε => ?_)
  by_cases hεt : ε = ⊤
  · rw [hεt]
    exact Filter.Eventually.of_forall (fun _ => le_top)
  · have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    let δ := ε.toReal/4
    have hδ : 0 < δ := by positivity
    have hd := ContinuousMap.toLp_denseRange Y nativeSigma (p:=(3:ℝ≥0∞)) ℝ (by simp)
    obtain ⟨g,hg⟩ := Metric.denseRange_iff.mp hd (hf.toLp f) δ hδ
    have hgM : MemLp (fun p => g p) (3:ℝ≥0∞) nativeSigma := ContinuousMap.memLp nativeSigma ℝ g
    have hcLp : (ContinuousMap.toLp (3:ℝ≥0∞) nativeSigma ℝ) g = hgM.toLp (⇑g) := by
      apply Lp.ext
      have hgc : ⇑((ContinuousMap.toLp (3:ℝ≥0∞) nativeSigma ℝ) g) =ᵐ[nativeSigma] ⇑g := by
        apply ContinuousMap.coeFn_toLp
      exact hgc.trans hgM.coeFn_toLp.symm
    have hDist : dist (hgM.toLp g) (hf.toLp f) < δ := by
      rw [hcLp] at hg
      have he : (fun p : S3 => g p-f p) = -(fun p : S3 => f p-g p) := by
        funext p
        change g p-f p = -(f p-g p)
        abel
      calc
        _ = (eLpNorm (fun p : S3 => g p-f p) (3:ℝ≥0∞) nativeSigma).toReal := Lp_dist_eq_toReal hgM hf
        _ = (eLpNorm (fun p : S3 => f p-g p) (3:ℝ≥0∞) nativeSigma).toReal := by rw [he,eLpNorm_neg]
        _ = _ := (Lp_dist_eq_toReal hf hgM).symm
        _ < δ := hg
    have hLt : eLpNorm (fun p => g p-f p) (3:ℝ≥0∞) nativeSigma < ENNReal.ofReal δ := by
      apply (ENNReal.toReal_lt_toReal (hgM.sub hf).eLpNorm_ne_top ENNReal.ofReal_ne_top).1
      rw [ENNReal.toReal_ofReal hδ.le]
      calc
        (eLpNorm (fun p => g p-f p) (3:ℝ≥0∞) nativeSigma).toReal =
          dist (hgM.toLp g) (hf.toLp f) := (Lp_dist_eq_toReal hgM hf).symm
        _ < δ := hDist
    have hLt' : eLpNorm (fun p => f p-g p) (3:ℝ≥0∞) nativeSigma < ENNReal.ofReal δ := by
      have hh : (fun p => f p-g p) = -(fun p => g p-f p) := by
        funext p
        change f p-g p = -(g p-f p)
        abel
      rw [hh, eLpNorm_neg]
      exact hLt
    filter_upwards [ENNReal.tendsto_nhds_zero.1 (averageOnNativeSphere_strong_L3_of_continuous g.continuous)
      (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)] with n hn
    let a := fun p => averageOnNativeSphere n f p-averageOnNativeSphere n g p
    let b := fun p => averageOnNativeSphere n g p-g p
    let c := fun p => g p-f p
    have ha1 : MemLp a (3:ℝ≥0∞) nativeSigma := (hA n).sub (averageOnNativeSphere_L3Contractive n hgM).1
    have hb1 : MemLp b (3:ℝ≥0∞) nativeSigma := (averageOnNativeSphere_L3Contractive n hgM).1.sub hgM
    have hc1 : MemLp c (3:ℝ≥0∞) nativeSigma := hgM.sub hf
    have ha : eLpNorm a (3:ℝ≥0∞) nativeSigma < ENNReal.ofReal δ := by
      rw [show a = averageOnNativeSphere n (fun p => f p-g p) from (averageOnNativeSphere_sub n (hf.integrable (by norm_num))
        (hgM.integrable (by norm_num))).symm]
      exact (averageOnNativeSphere_L3Contractive n (hf.sub hgM)).2.trans_lt hLt'
    have hTri : eLpNorm (fun p => averageOnNativeSphere n f p-f p) (3:ℝ≥0∞) nativeSigma ≤
        eLpNorm a 3 nativeSigma + eLpNorm b 3 nativeSigma + eLpNorm c 3 nativeSigma := by
      rw [show (fun p => averageOnNativeSphere n f p-f p) = (a+b)+c from funext (fun p => by
        change _ = (averageOnNativeSphere n f p-averageOnNativeSphere n g p)+(averageOnNativeSphere n g p-g p)+(g p-f p)
        abel)]
      have e1 : eLpNorm ((a+b)+c) (3:ℝ≥0∞) nativeSigma ≤ eLpNorm (a+b) 3 nativeSigma + eLpNorm c 3 nativeSigma :=
        eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 3)
      have e2 : eLpNorm (a+b) (3:ℝ≥0∞) nativeSigma ≤ eLpNorm a 3 nativeSigma + eLpNorm b 3 nativeSigma :=
        eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 3)
      exact e1.trans (add_le_add_left e2 (eLpNorm c (3:ℝ≥0∞) nativeSigma))
    let z : ℝ≥0∞ := ENNReal.ofReal δ
    have hnn : eLpNorm b (3:ℝ≥0∞) nativeSigma ≤ z := hn
    have hcc : eLpNorm c (3:ℝ≥0∞) nativeSigma ≤ z := hLt.le
    have hTwo : eLpNorm a (3:ℝ≥0∞) nativeSigma + eLpNorm b (3:ℝ≥0∞) nativeSigma ≤ z+z :=
      add_le_add ha.le hnn
    have hThree : eLpNorm a (3:ℝ≥0∞) nativeSigma + eLpNorm b (3:ℝ≥0∞) nativeSigma + eLpNorm c (3:ℝ≥0∞) nativeSigma
        ≤ z+z+z := add_le_add hTwo hcc
    have hnum : z+z+z ≤ ε := by
      change ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ ≤ ε
      rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (add_nonneg hδ.le hδ.le) hδ.le]
      have hδδ : δ+δ+δ ≤ ε.toReal := by dsimp [δ]; linarith
      exact (ENNReal.ofReal_le_ofReal hδδ).trans_eq (ENNReal.ofReal_toReal hεt)
    exact hTri.trans (hThree.trans hnum)



end NativeKernelNorms


/-- The same normalized radial read is used for the range and for the radial
extension of the actual physical sphere. Neither application uses the origin. -/
private def unitRadial (x : E4) : E4 := ‖x‖⁻¹ • x

private theorem unitRadial_norm {x : E4} (hx : x ≠ 0) : ‖unitRadial x‖ = 1 := by
  have hz : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [unitRadial, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ hz]

private theorem unitRadial_on_sphere (p : S3) : unitRadial (p : E4) = p := by
  rw [unitRadial, native_unit_norm p, inv_one, one_smul]

private theorem unitRadial_contDiffOn :
    ContDiffOn ℝ ∞ unitRadial ({0}ᶜ : Set E4) := by
  intro x hx
  have hxn : x ≠ 0 := by simpa using hx
  have hn : ContDiffAt ℝ ∞ (norm : E4 → ℝ) x := contDiffAt_norm ℝ hxn
  have hInv : ContDiffAt ℝ ∞ (fun z : E4 => ‖z‖⁻¹) x := hn.inv (norm_ne_zero_iff.mpr hxn)
  exact (hInv.smul contDiffAt_id).contDiffWithinAt

private theorem norm_native_fderiv {x : E4} (hx : x ≠ 0) (v : E4) :
    fderiv ℝ norm x v = ⟪x,v⟫_ℝ / ‖x‖ := by
  have hnz : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hN : ContDiffAt ℝ ∞ (norm : E4 → ℝ) x := contDiffAt_norm ℝ hx
  have hn : DifferentiableAt ℝ (norm : E4 → ℝ) x := hN.differentiableAt (by simp)
  have hd := congrArg (fun A : E4 →L[ℝ] ℝ => A v) (hn.hasFDerivAt.pow 2).fderiv
  rw [fderiv_norm_sq_apply] at hd
  simp only [_root_.smul_apply, _root_.add_apply, innerSL_apply_apply, smul_eq_mul, Nat.reduceSub,
    pow_one, two_nsmul] at hd
  apply (eq_div_iff hnz).2
  linarith only [show ⟪x,v⟫_ℝ + ⟪x,v⟫_ℝ =
    (‖x‖ + ‖x‖) * fderiv ℝ norm x v by simpa only [two_mul] using hd]

private theorem unitRadial_native_fderiv {x : E4} (hx : x ≠ 0) (v : E4) :
    fderiv ℝ unitRadial x v =
      ‖x‖⁻¹ • v - ((‖x‖⁻¹)^3 * ⟪x,v⟫_ℝ) • x := by
  have hnz : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hN : ContDiffAt ℝ ∞ (norm : E4 → ℝ) x := contDiffAt_norm ℝ hx
  have hn : DifferentiableAt ℝ (norm : E4 → ℝ) x := hN.differentiableAt (by simp)
  have hInv := (hasFDerivAt_inv hnz).comp x hn.hasFDerivAt
  have h := (hInv.smul (hasFDerivAt_id x)).fderiv
  change fderiv ℝ unitRadial x = _ at h
  rw [h]
  simp only [Function.comp_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, norm_native_fderiv hx v, smul_eq_mul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 1
  congr 1
  field_simp [hnz]

private theorem unitRadial_native_fderiv_on_sphere (p : S3) (v : E4) :
    fderiv ℝ unitRadial (p : E4) v = v - ⟪(p : E4),v⟫_ℝ • (p : E4) := by
  have hp : (p : E4) ≠ 0 := norm_ne_zero_iff.mp (by rw [native_unit_norm p]; exact one_ne_zero)
  rw [unitRadial_native_fderiv hp v, native_unit_norm p]
  simp

private theorem unitRadial_native_fderiv_on_X (p : S3) (i : Fin 3) :
    fderiv ℝ unitRadial (p : E4) (nativeX i p) = nativeX i p := by
  rw [unitRadial_native_fderiv_on_sphere, native_X_orthogonal, zero_smul, sub_zero]

private def ambientKernelExtension (n : ℕ) (F : S3 → E4) (x : E4) : E4 :=
  (mass n)⁻¹ • ambientPolynomial n F x

private theorem ambientKernelExtension_trace (n : ℕ) (F : S3 → E4) (p : S3) :
    ambientKernelExtension n F p = averageOnNativeSphere n F p :=
  (averageOnNativeSphere_eq n F p).symm

private theorem ambientKernelExtension_contDiff (n : ℕ) {F : S3 → E4}
    (hF : Integrable F nativeSigma) : ContDiff ℝ ∞ (ambientKernelExtension n F) :=
  (ambientPolynomial_contDiff n hF).const_smul _

private theorem ambientKernelExtension_native_norm_le (n : ℕ) {F : S3 → E4}
    (hF : ∀ p, ‖F p‖ = 1) (p : S3) :
    ‖ambientKernelExtension n F p‖ ≤ 1 := by
  rw [ambientKernelExtension_trace]
  calc
    _ ≤ ∫ q : S3, ‖normalizedKernel n p q • F q‖ ∂nativeSigma :=
      norm_integral_le_integral_norm _
    _ = (∫ q : S3, normalizedKernel n p q ∂nativeSigma) := by
      apply integral_congr_ae
      filter_upwards [] with q
      rw [norm_smul, Real.norm_of_nonneg (normalizedKernel_nonneg n p q), hF q, mul_one]
    _ = 1 := normalizedKernel_row_mass n p

section NativeLpTransfer

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [NormedSpace ℝ Y] [CompleteSpace Y] in
private theorem StrongNativeConvergence.toLp_tendsto {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {f : ℕ → S3 → Y} {g : S3 → Y} (hf : ∀ n, MemLp (f n) r nativeSigma) (hg : MemLp g r nativeSigma)
    (h : StrongNativeConvergence r f g) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  apply tendsto_iff_dist_tendsto_zero.2
  simp_rw [Lp_dist_eq_toReal]
  have hC := (ENNReal.continuousAt_toReal (show (0:ℝ≥0∞) ≠ ⊤ by simp)).tendsto.comp h
  change Tendsto (fun n => (eLpNorm (fun p => f n p-g p) r nativeSigma).toReal) atTop
    (𝓝 ((0:ℝ≥0∞).toReal)) at hC
  rwa [ENNReal.toReal_zero] at hC

omit [NormedSpace ℝ Y] [CompleteSpace Y] in
private theorem StrongNativeConvergence.of_toLp_tendsto {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {f : ℕ → S3 → Y} {g : S3 → Y} (hf : ∀ n, MemLp (f n) r nativeSigma) (hg : MemLp g r nativeSigma)
    (h : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g))) :
    StrongNativeConvergence r f g := by
  have ht := (tendsto_iff_dist_tendsto_zero.1 h)
  simp_rw [Lp_dist_eq_toReal] at ht
  unfold StrongNativeConvergence
  have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  have hEq : (fun n => ENNReal.ofReal ((eLpNorm (fun p => f n p-g p) r nativeSigma).toReal)) =
      (fun n => eLpNorm (fun p => f n p-g p) r nativeSigma) := by
    funext n
    exact ENNReal.ofReal_toReal ((hf n).sub hg).eLpNorm_ne_top
  rw [← hEq]
  change Tendsto (fun n => ENNReal.ofReal ((eLpNorm (fun p => f n p-g p) r nativeSigma).toReal)) atTop
    (𝓝 (ENNReal.ofReal 0)) at hh
  rwa [ENNReal.ofReal_zero] at hh

omit [NormedSpace ℝ Y] [CompleteSpace Y] in
private theorem StrongNativeConvergence.lower {p q : ℝ≥0∞} (hp : 0 < p) (hq : q ≠ ⊤) (hpq : p ≤ q)
    {f : ℕ → S3 → Y} {g : S3 → Y} (hf : ∀ n, MemLp (f n) q nativeSigma) (hg : MemLp g q nativeSigma)
    (h : StrongNativeConvergence q f g) :
    StrongNativeConvergence p f g := by
  let c := nativeSigma univ ^ (1/p.toReal - 1/q.toReal)
  have hc : c ≠ ⊤ := by
    apply (ENNReal.rpow_lt_top_of_nonneg ?_ (measure_ne_top nativeSigma _)).ne
    rw [sub_nonneg, one_div, one_div]
    exact inv_anti₀ (ENNReal.toReal_pos hp.ne' (ne_top_of_le_ne_top hq hpq)) (ENNReal.toReal_mono hq hpq)
  have hLim : Tendsto (fun n => eLpNorm (fun x => f n x - g x) q nativeSigma*c) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul h (Or.inr hc) tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ => bot_le)
    (fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq ((hf n).sub hg).aestronglyMeasurable)

omit [NormedSpace ℝ Y] [CompleteSpace Y] in
private theorem StrongNativeConvergence.add {r : ℝ≥0∞} (hr : 1 ≤ r)
    {f v : ℕ → S3 → Y} {g w : S3 → Y}
    (h1 : StrongNativeConvergence r f g) (h2 : StrongNativeConvergence r v w) :
    StrongNativeConvergence r (fun n p => f n p + v n p) (fun p => g p + w p) := by
  have hLim : Tendsto (fun n => eLpNorm (fun p => f n p-g p) r nativeSigma + eLpNorm (fun p => v n p-w p) r nativeSigma)
      atTop (𝓝 0) := by simpa only [add_zero] using Filter.Tendsto.add h1 h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ => bot_le)
  intro n
  change eLpNorm (fun p => (f n p+v n p)-(g p+w p)) r nativeSigma ≤ _
  rw [show (fun p => (f n p+v n p)-(g p+w p)) = (fun p => f n p-g p)+(fun p => v n p-w p) from
    funext (fun p => by change _ = (f n p-g p)+(v n p-w p); abel)]
  exact eLpNorm_add_le hr

omit [NormedSpace ℝ Y] [CompleteSpace Y] in
private theorem StrongNativeConvergence.sub' {r : ℝ≥0∞} (hr : 1 ≤ r)
    {f v : ℕ → S3 → Y} {g w : S3 → Y}
    (h1 : StrongNativeConvergence r f g) (h2 : StrongNativeConvergence r v w) :
    StrongNativeConvergence r (fun n p => f n p - v n p) (fun p => g p - w p) := by
  have hneg : StrongNativeConvergence r (fun n p => -v n p) (fun p => -w p) := by
    unfold StrongNativeConvergence at *
    have he (n : ℕ) : (fun p => -v n p - -w p) = -(fun p => v n p-w p) := by
      funext p
      change -v n p - -w p = -(v n p-w p)
      abel
    simp_rw [he, eLpNorm_neg]
    exact h2
  have ha : StrongNativeConvergence r (fun n p => f n p + -v n p) (fun p => g p + -w p) :=
    StrongNativeConvergence.add hr h1 hneg
  simpa only [sub_eq_add_neg] using ha


local instance : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (4:ℝ≥0∞) 4 2 := ⟨by
  change ((4:NNReal):ℝ≥0∞)⁻¹ + ((4:NNReal):ℝ≥0∞)⁻¹ = ((2:NNReal):ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by norm_num),← ENNReal.coe_inv (by norm_num),← ENNReal.coe_add]
  norm_num⟩



omit [CompleteSpace Y] in
private theorem strong_infinity_of_uniform {f : ℕ → S3 → Y} {g : S3 → Y}
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (h : TendstoUniformly f g atTop) :
    (∀ n, MemLp (f n) ∞ nativeSigma) ∧ MemLp g ∞ nativeSigma ∧ StrongNativeConvergence ∞ f g := by
  let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  have hm (n : ℕ) : MemLp (f n) ∞ nativeSigma :=
    ContinuousMap.memLp nativeSigma ℝ (⟨f n, hf n⟩ : C(S3,Y))
  have hgm : MemLp g ∞ nativeSigma := ContinuousMap.memLp nativeSigma ℝ (⟨g,hg⟩ : C(S3,Y))
  refine ⟨hm,hgm,?_⟩
  refine ENNReal.tendsto_nhds_zero.2 (fun ε hε => ?_)
  by_cases hεt : ε = ⊤
  · rw [hεt]
    exact Filter.Eventually.of_forall (fun _ => le_top)
  · let δ : ℝ := ε.toReal
    have hδ : 0 < δ := ENNReal.toReal_pos hε.ne' hεt
    filter_upwards [Metric.tendstoUniformly_iff.mp h δ hδ] with n hn
    have hNorm (p : S3) : ‖f n p-g p‖ ≤ δ := by
      have hp := hn p
      rw [dist_comm, dist_eq_norm] at hp
      exact hp.le
    have hEst := eLpNorm_le_of_ae_bound (μ:=nativeSigma) (p:=∞)
      ((hm n).sub hgm).aestronglyMeasurable (Filter.Eventually.of_forall hNorm)
    change eLpNorm (f n-g) ∞ nativeSigma ≤ ε
    simpa only [ENNReal.toReal_top, div_zero, _root_.inv_zero, ENNReal.rpow_zero, one_mul, δ,
      ENNReal.ofReal_toReal hεt] using hEst

end NativeLpTransfer

private theorem strong_native_bilin {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (B : E →L[ℝ] F →L[ℝ] G) {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    {u : ℕ → S3 → E} {v : ℕ → S3 → F} {x : S3 → E} {y : S3 → F}
    (hu : ∀ n, MemLp (u n) p nativeSigma) (hv : ∀ n, MemLp (v n) q nativeSigma)
    (hx : MemLp x p nativeSigma) (hy : MemLp y q nativeSigma)
    (hU : StrongNativeConvergence p u x) (hV : StrongNativeConvergence q v y) :
    (∀ n, MemLp (fun a => B (u n a) (v n a)) r nativeSigma) ∧
      MemLp (fun a => B (x a) (y a)) r nativeSigma ∧
      StrongNativeConvergence r (fun n a => B (u n a) (v n a)) (fun a => B (x a) (y a)) := by
  let T := B.holderL nativeSigma p q r
  have hActual {s : S3 → E} {t : S3 → F} (hs : MemLp s p nativeSigma) (ht : MemLp t q nativeSigma) :
      T (hs.toLp s) (ht.toLp t) =
        (B.memLp_of_bilin r hs ht).toLp (fun a => B (s a) (t a)) := by
    apply Lp.ext
    change (B.holder r (hs.toLp s) (ht.toLp t) : S3 → G) =ᵐ[nativeSigma]
      (B.memLp_of_bilin r hs ht).toLp (fun a => B (s a) (t a))
    filter_upwards [B.coeFn_holder (r := r) (hs.toLp s) (ht.toLp t), hs.coeFn_toLp, ht.coeFn_toLp,
      (B.memLp_of_bilin r hs ht).coeFn_toLp] with a h0 h1 h2 h3
    rw [h0,h1,h2,h3]
  have hl (n : ℕ) := B.memLp_of_bilin r (hu n) (hv n)
  have hr := B.memLp_of_bilin r hx hy
  refine ⟨hl,hr,StrongNativeConvergence.of_toLp_tendsto hl hr ?_⟩
  have hT : Continuous (fun z : Lp E p nativeSigma × Lp F q nativeSigma => T z.1 z.2) :=
    (T.continuous.comp continuous_fst).clm_apply continuous_snd
  have ht := hT.continuousAt.tendsto.comp ((hU.toLp_tendsto hu hx).prodMk_nhds (hV.toLp_tendsto hv hy))
  change Tendsto (fun n => T ((hu n).toLp (u n)) ((hv n).toLp (v n))) atTop
    (𝓝 (T (hx.toLp x) (hy.toLp y))) at ht
  simpa only [hActual] using ht


private theorem integral_native_L1 {f : ℕ → S3 → ℝ} {g : S3 → ℝ}
    (hf : ∀ n, MemLp (f n) 1 nativeSigma) (h : StrongNativeConvergence 1 f g) :
    Tendsto (fun n => ∫ p, f n p ∂nativeSigma) atTop (𝓝 (∫ p, g p ∂nativeSigma)) :=
  tendsto_integral_of_L1' g (Filter.Eventually.of_forall
    fun n => (memLp_one_iff_integrable).mp (hf n)) h

private theorem nativeL3_smooth_test_integrals {f : ℕ → S3 → ℝ} {g : S3 → ℝ}
    (hf : ∀ n, MemLp (f n) 3 nativeSigma) (hg : MemLp g 3 nativeSigma) (hf₀ : StrongNativeConvergence 3 f g)
    (φ : S3 → ℝ) (hφ : Continuous φ) :
    Tendsto (fun n => ∫ p, φ p * f n p ∂nativeSigma) atTop (𝓝 (∫ p, φ p * g p ∂nativeSigma)) := by
  let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : ENNReal.HolderTriple (∞ : ℝ≥0∞) 3 3 := ⟨by norm_num⟩
  have hφM : MemLp φ ∞ nativeSigma := ContinuousMap.memLp nativeSigma ℝ (⟨φ,hφ⟩ : C(S3,ℝ))
  have hZero : StrongNativeConvergence ∞ (fun _ : ℕ => φ) φ := by
    have hz : (fun p : S3 => φ p-φ p) = (0 : S3 → ℝ) := by funext p; simp only [sub_self,Pi.zero_apply]
    change Tendsto (fun _ : ℕ => eLpNorm (fun p : S3 => φ p-φ p) ∞ nativeSigma) atTop (𝓝 0)
    rw [hz,eLpNorm_zero]
    exact tendsto_const_nhds
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  obtain ⟨hp, hg', hpT⟩ := strong_native_bilin B (r:=3) (fun _ => hφM) hf hφM hg hZero hf₀
  have hLow := hpT.lower (by norm_num : (0:ℝ≥0∞) < 1) (by norm_num : (3:ℝ≥0∞) ≠ ⊤)
    (by norm_num : (1:ℝ≥0∞) ≤ 3) hp hg'
  exact integral_native_L1 (fun n => (hp n).mono_exponent (by norm_num)) hLow

/-- The weak rows of a genuine unit-quaternion gauge are actually tangent. The
same scalar kernel is used to recover the a.e. equality after smooth tests. -/
private theorem weak_gauge_rows_are_tangent {F : S3 → E4} {D : Fin 3 → S3 → E4}
    (hF : Continuous F) (hUnit : ∀ p, ‖F p‖ = 1)
    (hD : ∀ i, MemLp (D i) 3 nativeSigma) (hRow : HasOriginalNativeGaugeRows F D) (i : Fin 3) :
    ∀ᵐ p ∂nativeSigma, ⟪F p,D i p⟫_ℝ = 0 := by
  let A (n : ℕ) := ambientKernelExtension n F
  let Dₙ (n : ℕ) := averageOnNativeSphere n (D i)
  let tₙ (n : ℕ) (p : S3) := ⟪A n p,Dₙ n p⟫_ℝ
  let t (p : S3) := ⟪F p,D i p⟫_ℝ
  have hFi : Integrable F nativeSigma := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA (n : ℕ) : ContDiff ℝ ∞ (A n) := ambientKernelExtension_contDiff n hFi
  have hAcon (n : ℕ) : Continuous (fun p : S3 => A n p) :=
    (hA n).continuous.comp continuous_subtype_val
  have hAunif : TendstoUniformly (fun (n : ℕ) (p : S3) => A n p) F atTop := by
    simpa only [A,ambientKernelExtension_trace] using averageOnNativeSphere_uniform hF
  obtain ⟨hAM,hFM,hAT⟩ := strong_infinity_of_uniform hAcon hF hAunif
  have hDM (n : ℕ) : MemLp (Dₙ n) 3 nativeSigma := (averageOnNativeSphere_L3Contractive n (hD i)).1
  have hDT : StrongNativeConvergence 3 Dₙ (D i) := averageOnNativeSphere_strong_L3 (hD i)
  let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : ENNReal.HolderTriple (∞ : ℝ≥0∞) 3 3 := ⟨by norm_num⟩
  let innerMap : E4 →L[ℝ] E4 →L[ℝ] ℝ := innerSL ℝ
  obtain ⟨htn,ht,htT⟩ : (∀ n, MemLp (tₙ n) 3 nativeSigma) ∧ MemLp t 3 nativeSigma ∧
      StrongNativeConvergence 3 tₙ t :=
    strong_native_bilin innerMap (r:=3) hAM hDM hFM (hD i) hAT hDT
  have hTest (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) : (∫ p : S3, φ p * t p ∂nativeSigma) = 0 := by
    let dφ (p : S3) := fderiv ℝ φ (p : E4) (nativeX i p)
    have hφc : Continuous (fun p : S3 => φ p) := hφ.continuous.comp continuous_subtype_val
    have hdφ : Continuous dφ :=
      ((hφ.fderiv_right (m:=∞) (by simp)).continuous.comp continuous_subtype_val).clm_apply
        ((nativeX i).continuous.comp continuous_subtype_val)
    have hDnc (n : ℕ) : Continuous (Dₙ n) :=
      averageOnNativeSphere_continuous n ((hD i).integrable (by norm_num))
    have htC (n : ℕ) : Continuous (tₙ n) := (hAcon n).inner (hDnc n)
    have hDer (n : ℕ) (p : S3) :
        fderiv ℝ (fun x : E4 => φ x * ‖A n x‖^2) (p : E4) (nativeX i p) =
          dφ p * ‖A n p‖^2 + 2 * (φ p * tₙ n p) := by
      have hφ' := (hφ.differentiable (by simp) (p : E4)).hasFDerivAt
      have hAn' := ((hA n).differentiable (by simp) (p : E4)).hasFDerivAt
      have hd := congrArg (fun L : E4 →L[ℝ] ℝ => L (nativeX i p)) (hφ'.mul hAn'.norm_sq).fderiv
      change fderiv ℝ (φ * fun x : E4 => ‖A n x‖^2) (p:E4) (nativeX i p) = _
      rw [hd]
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, dφ, tₙ, smul_eq_mul]
      have hRowAt : fderiv ℝ (A n) (p : E4) (nativeX i p) = Dₙ n p :=
        ambientPolynomial_has_exact_gauge_rows n hFi hRow p i
      rw [hRowAt]
      ring
    have hZero (n : ℕ) : (∫ p : S3, dφ p * ‖A n p‖^2 ∂nativeSigma) +
        2 * (∫ p : S3, φ p * tₙ n p ∂nativeSigma) = 0 := by
      let ψ := fun x : E4 => φ x * ‖A n x‖^2
      have hψ : ContDiff ℝ ∞ ψ := hφ.mul ((hA n).norm_sq ℝ)
      have hZ := Xd_integral_zero i hψ
      change (∫ p : S3, fderiv ℝ ψ (p:E4) (nativeX i p) ∂nativeSigma) = 0 at hZ
      simp_rw [ψ, hDer n] at hZ
      have h1 : Integrable (fun p : S3 => dφ p * ‖A n p‖^2) nativeSigma :=
        (hdφ.mul ((hAcon n).norm.pow 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable (fun p : S3 => φ p * tₙ n p) nativeSigma :=
        (hφc.mul (htC n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rwa [integral_add h1 (h2.const_mul 2), integral_const_mul] at hZ
    have hT1 : Tendsto (fun n => ∫ p : S3, dφ p * ‖A n p‖^2 ∂nativeSigma) atTop
        (𝓝 (∫ p : S3, dφ p ∂nativeSigma)) := by
      have hOn n p := ambientKernelExtension_native_norm_le n hUnit p
      apply tendsto_integral_of_dominated_convergence (fun p : S3 => ‖dφ p‖)
      · exact fun n => (hdφ.mul ((hAcon n).norm.pow 2)).aestronglyMeasurable
      · exact hdφ.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · intro n
        filter_upwards [] with p
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_right (norm_nonneg _) (by nlinarith [hOn n p, norm_nonneg (A n p)])
      · filter_upwards [] with p
        have h := (hAunif.tendsto_at p).norm.pow 2
        simpa only [hUnit p,one_pow,mul_one] using tendsto_const_nhds.mul h
    have hT2 := nativeL3_smooth_test_integrals htn ht htT (fun p => φ p) hφc
    have h2 := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2)).mul hT2
    have hSum := hT1.add h2
    have hConst : Tendsto (fun n => (∫ p : S3, dφ p * ‖A n p‖^2 ∂nativeSigma) +
        2 * (∫ p : S3, φ p * tₙ n p ∂nativeSigma)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun n => (hZero n).symm
    have hDerZero := Xd_integral_zero i hφ
    change (∫ p : S3, dφ p ∂nativeSigma) = 0 at hDerZero
    linarith only [tendsto_nhds_unique hSum hConst, hDerZero]
  have hAvg (n : ℕ) : averageOnNativeSphere n t = 0 := by
    funext p
    rw [averageOnNativeSphere_eq, ambientPolynomial]
    simp only [smul_eq_mul, hTest (rawKernel n p) (rawKernel_smooth_right n p), mul_zero, Pi.zero_apply]
  have htStrong := averageOnNativeSphere_strong_L3 ht
  have hZeroNorm : eLpNorm t 3 nativeSigma = 0 := by
    have he (n : ℕ) : (fun p : S3 => averageOnNativeSphere n t p - t p) = -t := by
      rw [hAvg]
      funext p
      simp only [Pi.zero_apply,zero_sub,Pi.neg_apply]
    have hN : Tendsto (fun _ : ℕ => eLpNorm t 3 nativeSigma) atTop (𝓝 0) := by
      simpa only [StrongNativeConvergence,he,eLpNorm_neg] using htStrong
    exact tendsto_nhds_unique tendsto_const_nhds hN
  exact (eLpNorm_eq_zero_iff (by norm_num : (3:ℝ≥0∞) ≠ 0)).mp hZeroNorm



open private actual_frame_vector_expansion from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate
open private frame_first frame_inner from
  KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature

local notation "nativeFrame4" => _root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature.frame4
local notation "nativeFrame3" => _root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature.frame3

private theorem unitRadial_native_fderiv_decompose (p : S3) (v : E4) :
    fderiv ℝ unitRadial (p : E4) v = ∑ i : Fin 3, ⟪v,nativeX i p⟫_ℝ • nativeX i p := by
  rw [unitRadial_native_fderiv_on_sphere]
  have hd := actual_frame_vector_expansion p v
  rw [Fin.sum_univ_succ,frame_first] at hd
  symm
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  calc
    ⟪(p:E4),v⟫_ℝ • (p:E4) + ∑ i : Fin 3, ⟪v,nativeX i p⟫_ℝ • nativeX i p =
        ⟪(p:E4),v⟫_ℝ • (p:E4) +
          ∑ i : Fin 3, ⟪nativeFrame4 p i.succ,v⟫_ℝ • nativeFrame4 p i.succ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.the_same_native_X_is_its_actual_positive_frame,
        real_inner_comm v]
      rfl
    _ = v := hd

private def physicalToNative (center : E4) (r : ℝ) (x : E4) : E4 :=
  r⁻¹ • (x-center)

private theorem physicalToNative_actual (center : E4) {r : ℝ} (hr : 0 < r) (x : E4) :
    physicalToNative center r (actualAtPhysical center r x) = x := by
  change r⁻¹ • ((center+r • x)-center) = x
  simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private theorem physicalToNative_not_center {center x : E4} {r : ℝ} (hr : 0 < r) (hx : x ≠ center) :
    physicalToNative center r x ≠ 0 :=
  smul_ne_zero (inv_ne_zero hr.ne') (sub_ne_zero.mpr hx)

private theorem physicalToNative_smooth (center : E4) (r : ℝ) :
    ContDiff ℝ ∞ (physicalToNative center r) :=
  (contDiff_id.sub contDiff_const).const_smul r⁻¹

private theorem physicalToNative_deriv (center x : E4) (r : ℝ) :
    HasFDerivAt (physicalToNative center r)
      (r⁻¹ • ContinuousLinearMap.id ℝ E4) x :=
  ((hasFDerivAt_id x).sub_const center).const_smul r⁻¹

private theorem quaternionReadCont : Continuous (actualReadQ : Mat → E4) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp ?_
  apply continuous_pi
  intro i
  fin_cases i <;>
    first
    | exact Complex.continuous_re.comp (continuous_apply_apply _ _)
    | exact Complex.continuous_im.comp (continuous_apply_apply _ _)

private def ambientGaugeFromNativeAverage (center : E4) (r : ℝ) (A : E4 → E4) (x : E4) : Mat :=
  actualEncodeQ (unitRadial (A (unitRadial (physicalToNative center r x))))

private theorem ambientGaugeFromNativeAverage_on_physical (center : E4) {r : ℝ}
    (hr : 0 < r) (A : E4 → E4) :
    actualGaugeRead center r (ambientGaugeFromNativeAverage center r A) =
      (fun x => unitRadial (A (unitRadial x))) := by
  have h := OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates.the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume
  funext x
  change actualReadQ (actualEncodeQ (unitRadial (A (unitRadial
    (physicalToNative center r (actualAtPhysical center r x)))))) = unitRadial (A (unitRadial x))
  rw [physicalToNative_actual center hr x]
  exact (h.1 _).1

private theorem ambientGaugeFromNativeAverage_actual_shell (center : E4) {r : ℝ} (hr : 0 < r)
    (A : E4 → E4) (hA : ContDiff ℝ ∞ A) (hnz : ∀ p : S3, A p ≠ 0) :
    let O := ({center}ᶜ : Set E4)
    let G := ambientGaugeFromNativeAverage center r A
    IsOpen O ∧ (∀ p : S3, actualAtPhysical center r p ∈ O) ∧
      ContDiffOn ℝ ∞ G O ∧ (∀ x ∈ O, G x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  intro O G
  let R (x : E4) := unitRadial (physicalToNative center r x)
  have hn (x : E4) (hx : x ∈ O) : physicalToNative center r x ≠ 0 :=
    physicalToNative_not_center hr (by simpa only [O,mem_compl_iff,mem_singleton_iff] using hx)
  have hR (x : E4) (hx : x ∈ O) : R x ∈ Metric.sphere (0 : E4) 1 :=
    mem_sphere_zero_iff_norm.mpr (unitRadial_norm (hn x hx))
  have hA' (x : E4) (hx : x ∈ O) : A (R x) ≠ 0 := hnz ⟨R x,hR x hx⟩
  have hRc : ContDiffOn ℝ ∞ R O :=
    unitRadial_contDiffOn.comp (physicalToNative_smooth center r).contDiffOn (fun x hx => hn x hx)
  have hAR : ContDiffOn ℝ ∞ (A ∘ R) O :=
    (hA.contDiffOn : ContDiffOn ℝ ∞ A univ).comp hRc (fun _ _ => mem_univ _)
  have hFu : ContDiffOn ℝ ∞ (unitRadial ∘ A ∘ R) O :=
    unitRadial_contDiffOn.comp hAR (fun x hx => hA' x hx)
  have hQ := OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates.the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume
  have hQcd : ContDiff ℝ ∞ (actualEncodeQ : E4 → Mat) := hQ.2.2.2.1
  refine ⟨isClosed_singleton.isOpen_compl,?_,hQcd.comp_contDiffOn hFu,?_⟩
  · intro p
    have hpn : (p : E4) ≠ 0 := norm_ne_zero_iff.mp (by rw [native_unit_norm p]; exact one_ne_zero)
    intro hp
    have hs : actualAtPhysical center r (p : E4) = center := hp
    have hp' : physicalToNative center r (actualAtPhysical center r (p : E4)) = 0 := by
      rw [hs]; simp [physicalToNative]
    rw [physicalToNative_actual center hr] at hp'
    exact hpn hp'
  · intro x hx
    exact hQ.2.1 _ (unitRadial_norm (hA' x hx))


private theorem strong_native_clm {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (L : E →L[ℝ] G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ℕ → S3 → E} {x : S3 → E} (hu : ∀ n, MemLp (u n) p nativeSigma)
    (hx : MemLp x p nativeSigma) (h : StrongNativeConvergence p u x) :
    (∀ n, MemLp (fun a => L (u n a)) p nativeSigma) ∧ MemLp (fun a => L (x a)) p nativeSigma ∧
      StrongNativeConvergence p (fun n a => L (u n a)) (fun a => L (x a)) := by
  have hM {f : S3 → E} (hf : MemLp f p nativeSigma) : MemLp (fun a => L (f a)) p nativeSigma :=
    L.comp_memLp' hf
  have heq {f : S3 → E} (hf : MemLp f p nativeSigma) :
      L.compLpL p nativeSigma (hf.toLp f) = (hM hf).toLp (fun a => L (f a)) := by
    apply Lp.ext
    filter_upwards [L.coeFn_compLpL (hf.toLp f), hf.coeFn_toLp, (hM hf).coeFn_toLp] with a h0 h1 h2
    rw [h0,h1,h2]
  refine ⟨fun n => hM (hu n),hM hx,StrongNativeConvergence.of_toLp_tendsto (fun n => hM (hu n)) (hM hx) ?_⟩
  have ht := (L.compLpL p nativeSigma).continuous.continuousAt.tendsto.comp (h.toLp_tendsto hu hx)
  change Tendsto (fun n => L.compLpL p nativeSigma ((hu n).toLp (u n))) atTop
    (𝓝 (L.compLpL p nativeSigma (hx.toLp x))) at ht
  simpa only [heq] using ht

private theorem strong_native_sum_real {J : Type*} (s : Finset J)
    {f : J → ℕ → S3 → ℝ} {g : J → S3 → ℝ}
    (h : ∀ j ∈ s, (∀ n, MemLp (f j n) 1 nativeSigma) ∧ MemLp (g j) 1 nativeSigma ∧
      StrongNativeConvergence 1 (f j) (g j)) :
    (∀ n, MemLp (fun p => ∑ j ∈ s, f j n p) 1 nativeSigma) ∧
      MemLp (fun p => ∑ j ∈ s, g j p) 1 nativeSigma ∧
      StrongNativeConvergence 1 (fun n p => ∑ j ∈ s, f j n p) (fun p => ∑ j ∈ s, g j p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_,?_,?_⟩
    · intro n
      simp only [Finset.sum_empty]
      exact (MemLp.zero : MemLp (0 : S3 → ℝ) 1 nativeSigma)
    · simp only [Finset.sum_empty]
      exact (MemLp.zero : MemLp (0 : S3 → ℝ) 1 nativeSigma)
    · simp only [StrongNativeConvergence,Finset.sum_empty,sub_self]
      change Tendsto (fun _ : ℕ => eLpNorm (0 : S3 → ℝ) 1 nativeSigma) atTop (𝓝 0)
      rw [eLpNorm_zero]
      exact tendsto_const_nhds
  | insert j s hj ih =>
    obtain ⟨hfn,hgn,hTj⟩ := h j (Finset.mem_insert_self _ _)
    obtain ⟨hfs,hgs,hTs⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    refine ⟨?_,?_,?_⟩
    · intro n
      simp only [Finset.sum_insert hj]
      exact (hfn n).add (hfs n)
    · simp only [Finset.sum_insert hj]
      exact hgn.add hgs
    · simpa only [Finset.sum_insert hj] using
        StrongNativeConvergence.add (by norm_num : (1:ℝ≥0∞) ≤ 1) hTj hTs

private def normalFirstGaugeJac (F : S3 → E4) (D : Fin 3 → S3 → E4) (p : S3) : ℝ :=
  (Matrix.of (fun i j : Fin 4 => (![F p,D 0 p,D 1 p,D 2 p] j : E4) i) :
    Matrix (Fin 4) (Fin 4) ℝ).det

private theorem normalFirstGaugeJac_strong {Fₙ : ℕ → S3 → E4} {F : S3 → E4}
    {Dₙ : ℕ → Fin 3 → S3 → E4} {D : Fin 3 → S3 → E4}
    (hFm : ∀ n, MemLp (Fₙ n) ∞ nativeSigma) (hF : MemLp F ∞ nativeSigma) (hFT : StrongNativeConvergence ∞ Fₙ F)
    (hDm : ∀ i n, MemLp (Dₙ n i) 3 nativeSigma) (hD : ∀ i, MemLp (D i) 3 nativeSigma)
    (hDT : ∀ i, StrongNativeConvergence 3 (fun n => Dₙ n i) (D i)) :
    (∀ n, MemLp (normalFirstGaugeJac (Fₙ n) (Dₙ n)) 1 nativeSigma) ∧
      MemLp (normalFirstGaugeJac F D) 1 nativeSigma ∧
      StrongNativeConvergence 1 (fun n => normalFirstGaugeJac (Fₙ n) (Dₙ n))
        (normalFirstGaugeJac F D) := by
  classical
  let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let p32 : ℝ≥0∞ := ((3:ℝ≥0∞)⁻¹+(3:ℝ≥0∞)⁻¹)⁻¹
  have hp_inv : p32⁻¹ = (3:ℝ≥0∞)⁻¹ + (3:ℝ≥0∞)⁻¹ := inv_inv _
  have happ : (3:ℝ≥0∞)⁻¹ + (3:ℝ≥0∞)⁻¹ + (3:ℝ≥0∞)⁻¹ = 1 := by
    let a : NNReal := 3
    change ((a:NNReal):ℝ≥0∞)⁻¹ + ((a:NNReal):ℝ≥0∞)⁻¹ + ((a:NNReal):ℝ≥0∞)⁻¹ = 1
    have ha : a ≠ 0 := by norm_num [a]
    have h : a⁻¹ + a⁻¹ + a⁻¹ = 1 := by norm_num [a]
    simpa only [ENNReal.coe_add,ENNReal.coe_inv ha,ENNReal.coe_one] using
      congrArg (fun x : NNReal => (x : ℝ≥0∞)) h
  have hp_ge : 1 ≤ p32 := by
    have hle : p32⁻¹ ≤ (1:ℝ≥0∞)⁻¹ := by
      rw [hp_inv,inv_one,← happ]
      exact self_le_add_right _ _
    exact ENNReal.inv_le_inv.mp hle
  let _ : Fact (1 ≤ p32) := ⟨hp_ge⟩
  let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : ENNReal.HolderTriple (∞ : ℝ≥0∞) 3 3 := ⟨by norm_num⟩
  let _ : ENNReal.HolderTriple (3 : ℝ≥0∞) 3 p32 := ⟨hp_inv.symm⟩
  let _ : ENNReal.HolderTriple p32 3 1 := ⟨by rw [hp_inv,inv_one,happ]⟩
  let _ : ENNReal.HolderTriple (∞ : ℝ≥0∞) 1 1 := ⟨by norm_num⟩
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let s (perm : Equiv.Perm (Fin 4)) : ℝ := (Equiv.Perm.sign perm : ℤ)
  let term (perm : Equiv.Perm (Fin 4)) (f : S3 → E4) (d : Fin 3 → S3 → E4) (p : S3) : ℝ :=
    s perm * ((f p (perm 0) * d 0 p (perm 1)) * d 1 p (perm 2) * d 2 p (perm 3))
  have hTerm (perm : Equiv.Perm (Fin 4)) (_ : perm ∈ Finset.univ) :
      (∀ n, MemLp (term perm (Fₙ n) (Dₙ n)) 1 nativeSigma) ∧ MemLp (term perm F D) 1 nativeSigma ∧
        StrongNativeConvergence 1 (fun n => term perm (Fₙ n) (Dₙ n)) (term perm F D) := by
    obtain ⟨h0n,h0,h0t⟩ := strong_native_clm (EuclideanSpace.proj (perm 0)) hFm hF hFT
    obtain ⟨h1n,h1,h1t⟩ := strong_native_clm (EuclideanSpace.proj (perm 1)) (hDm 0) (hD 0) (hDT 0)
    obtain ⟨h2n,h2,h2t⟩ := strong_native_clm (EuclideanSpace.proj (perm 2)) (hDm 1) (hD 1) (hDT 1)
    obtain ⟨h3n,h3,h3t⟩ := strong_native_clm (EuclideanSpace.proj (perm 3)) (hDm 2) (hD 2) (hDT 2)
    obtain ⟨hAn,hA,hAT⟩ := strong_native_bilin B (r:=3) h0n h1n h0 h1 h0t h1t
    obtain ⟨hBn,hB,hBT⟩ := strong_native_bilin B (r:=p32) hAn h2n hA h2 hAT h2t
    obtain ⟨hCn,hC,hCT⟩ := strong_native_bilin B (r:=1) hBn h3n hB h3 hBT h3t
    have hc : MemLp (fun _ : S3 => s perm) ∞ nativeSigma := memLp_const _
    have hcs : StrongNativeConvergence ∞ (fun _ _ => s perm) (fun _ => s perm) := by
      simp only [StrongNativeConvergence,sub_self]
      change Tendsto (fun _ : ℕ => eLpNorm (0 : S3 → ℝ) ∞ nativeSigma) atTop (𝓝 0)
      rw [eLpNorm_zero]
      exact tendsto_const_nhds
    exact strong_native_bilin B (r:=1) (fun _ => hc) hCn hc hC hcs hCT
  have hEq (f : S3 → E4) (d : Fin 3 → S3 → E4) :
      normalFirstGaugeJac f d = fun p => ∑ a ∈ Finset.univ, term a f d p := by
    funext p
    simp [normalFirstGaugeJac, Matrix.det_apply', Fin.prod_univ_four, term, s]
  simpa only [hEq] using strong_native_sum_real Finset.univ hTerm


private theorem native_kernel_eventually_nonzero {F : S3 → E4} (hF : Continuous F)
    (hUnit : ∀ p, ‖F p‖ = 1) :
    ∃ N : ℕ, ∀ (n : ℕ) (p : S3), ‖ambientKernelExtension (N+n) F p - F p‖ < 1 / 4 ∧
      ambientKernelExtension (N+n) F p ≠ 0 := by
  have h := Metric.tendstoUniformly_iff.mp (averageOnNativeSphere_uniform hF) (1/4) (by norm_num)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨N,fun n p => ?_⟩
  have hp := hN (N+n) (by omega) p
  rw [dist_comm, dist_eq_norm, ← ambientKernelExtension_trace] at hp
  refine ⟨hp,fun hz => ?_⟩
  rw [hz,zero_sub,norm_neg,hUnit p] at hp
  norm_num at hp

private theorem native_index_shift_tendsto (N : ℕ) :
    Tendsto (fun n : ℕ => N+n) atTop atTop :=
  tendsto_atTop.2 fun k => (Filter.eventually_ge_atTop k).mono fun n h => by omega

private theorem normalize_error_against_a_unit {x y : E4} (hx : x ≠ 0) (hy : ‖y‖ = 1) :
    ‖unitRadial x-y‖ ≤ 2 * ‖x-y‖ := by
  have hLin : unitRadial x-x = (‖x‖⁻¹-1) • x := by
    rw [sub_smul,one_smul,unitRadial]
  have hLen : ‖unitRadial x-x‖ = |1-‖x‖| := by
    rw [hLin,norm_smul,Real.norm_eq_abs]
    calc
      |‖x‖⁻¹-1| * ‖x‖ = |(‖x‖⁻¹-1)*‖x‖| := by rw [abs_mul, abs_of_nonneg (norm_nonneg x)]
      _ = |1-‖x‖| := by
        congr 1
        rw [sub_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul]
  calc
    _ ≤ ‖unitRadial x-x‖+‖x-y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖x-y‖+‖x-y‖ := by
      rw [hLen]
      have ht := abs_norm_sub_norm_le x y
      rw [hy, abs_sub_comm] at ht
      linarith only [ht]
    _ = _ := (two_mul _).symm

private theorem normalizing_native_uniform_limit {F : S3 → E4} (hF : Continuous F)
    (hUnit : ∀ p, ‖F p‖ = 1) (N : ℕ)
    (hn : ∀ n (p : S3), ambientKernelExtension (N+n) F p ≠ 0) :
    TendstoUniformly (fun (n : ℕ) (p : S3) => unitRadial (ambientKernelExtension (N+n) F p)) F atTop := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  have hh := Metric.tendstoUniformly_iff.mp (averageOnNativeSphere_uniform hF) (ε/2) (half_pos hε)
  filter_upwards [(native_index_shift_tendsto N).eventually hh] with n nn p
  have h := nn p
  rw [dist_comm, dist_eq_norm, ← ambientKernelExtension_trace] at h
  rw [dist_comm, dist_eq_norm]
  exact (normalize_error_against_a_unit (hn n p) (hUnit p)).trans_lt (by linarith only [h])

private theorem native_uniform_comp_constant {a : ℝ} {U : ℕ → S3 → ℝ}
    (hU : TendstoUniformly U (fun _ => a) atTop) {g : ℝ → ℝ} (hg : ContinuousAt g a) :
    TendstoUniformly (fun n p => g (U n p)) (fun _ => g a) atTop := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.1 hg ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hU δ hδ] with n hn p
  exact (dist_comm _ _).trans_lt (hd ((dist_comm _ _).trans_lt (hn p)))

private theorem native_norm_uniform_to_one {A : ℕ → S3 → E4} {F : S3 → E4}
    (hUnit : ∀ p, ‖F p‖ = 1) (hA : TendstoUniformly A F atTop) :
    TendstoUniformly (fun n p => ‖A n p‖) (fun _ => (1 : ℝ)) atTop := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp hA ε hε] with n hn p
  rw [← hUnit p, dist_comm, Real.dist_eq]
  have hp := hn p
  rw [dist_comm,dist_eq_norm] at hp
  exact (abs_norm_sub_norm_le _ _).trans_lt hp

private theorem normalized_native_derivative_strong {F : S3 → E4} {D : Fin 3 → S3 → E4}
    (hF : Continuous F) (hUnit : ∀ p, ‖F p‖ = 1)
    (hD : ∀ i, MemLp (D i) 3 nativeSigma) (hRow : HasOriginalNativeGaugeRows F D)
    (N : ℕ) (hn : ∀ n (p : S3), ambientKernelExtension (N+n) F p ≠ 0) (i : Fin 3) :
    let B (n : ℕ) (p : S3) :=
      fderiv ℝ (unitRadial ∘ ambientKernelExtension (N+n) F) (p : E4) (nativeX i p)
    (∀ n, MemLp (B n) 3 nativeSigma) ∧ StrongNativeConvergence 3 B (D i) := by
  intro B
  let A n := ambientKernelExtension (N+n) F
  let d n := averageOnNativeSphere (N+n) (D i)
  let c (n : ℕ) (p : S3) := ‖A n p‖⁻¹
  let tₙ (n : ℕ) (p : S3) := ⟪A n p, d n p⟫_ℝ
  let t (p : S3) := ⟪F p,D i p⟫_ℝ
  have hFi : Integrable F nativeSigma := hF.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hCD (n : ℕ) : ContDiff ℝ ∞ (A n) := ambientKernelExtension_contDiff _ hFi
  have hAc (n : ℕ) : Continuous (fun p : S3 => A n p) :=
    (hCD n).continuous.comp continuous_subtype_val
  have hAU : TendstoUniformly (fun n (p : S3) => A n p) F atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [(native_index_shift_tendsto N).eventually
      (Metric.tendstoUniformly_iff.mp (averageOnNativeSphere_uniform hF) ε hε)] with n hn' p
    simpa only [A,ambientKernelExtension_trace] using hn' p
  obtain ⟨hAm,hFm,hAt⟩ := strong_infinity_of_uniform hAc hF hAU
  have hc (n : ℕ) : Continuous (c n) :=
    (hAc n).norm.inv₀ (fun p => norm_ne_zero_iff.mpr (hn n p))
  have hCU : TendstoUniformly c (fun _ => (1:ℝ)) atTop := by
    simpa only [inv_one] using native_uniform_comp_constant
      (native_norm_uniform_to_one hUnit hAU) (continuousAt_inv₀ (by norm_num : (1:ℝ) ≠ 0))
  have hC3U : TendstoUniformly (fun n p => (c n p)^3) (fun _ => (1:ℝ)) atTop := by
    have hPow : ContinuousAt (fun x : ℝ => x^3) (1:ℝ) := (continuous_id.pow 3).continuousAt
    simpa only [one_pow] using native_uniform_comp_constant hCU hPow
  obtain ⟨hCm,h1,hCt⟩ := strong_infinity_of_uniform hc continuous_const hCU
  obtain ⟨hC3m,h1',hC3t⟩ := strong_infinity_of_uniform (fun n => (hc n).pow 3) continuous_const hC3U
  have hdM (n : ℕ) : MemLp (d n) 3 nativeSigma := (averageOnNativeSphere_L3Contractive _ (hD i)).1
  have hdT : StrongNativeConvergence 3 d (D i) :=
    (averageOnNativeSphere_strong_L3 (hD i)).comp (native_index_shift_tendsto N)
  let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : ENNReal.HolderTriple (∞ : ℝ≥0∞) 3 3 := ⟨by norm_num⟩
  let inn : E4 →L[ℝ] E4 →L[ℝ] ℝ := innerSL ℝ
  let sm : ℝ →L[ℝ] E4 →L[ℝ] E4 := ContinuousLinearMap.lsmul ℝ ℝ
  let mr : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  obtain ⟨hTn,hTm,hTt⟩ : (∀ n, MemLp (tₙ n) 3 nativeSigma) ∧ MemLp t 3 nativeSigma ∧
      StrongNativeConvergence 3 tₙ t :=
    strong_native_bilin inn (r:=3) hAm hdM hFm (hD i) hAt hdT
  obtain ⟨hLnm,hLm,hLt⟩ := strong_native_bilin sm (r:=3) hCm hdM h1 (hD i) hCt hdT
  obtain ⟨hPnm,hPm,hPt⟩ := strong_native_bilin mr (r:=3) hC3m hTn h1' hTm hC3t hTt
  obtain ⟨hRnm,hRm,hRt⟩ := strong_native_bilin sm.flip (r:=3) hAm hPnm hFm hPm hAt hPt
  have hFormula (n : ℕ) (p : S3) :
      B n p = sm (c n p) (d n p) - sm (mr ((c n p)^3) (tₙ n p)) (A n p) := by
    have hIn := ((hCD n).differentiable (by simp) (p : E4)).hasFDerivAt
    have hOut := ((unitRadial_contDiffOn (A n p) (hn n p)).contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds (hn n p))).differentiableAt (by simp)
    have hComp := (hOut.hasFDerivAt.comp (p : E4) hIn).fderiv
    rw [show B n p = fderiv ℝ (unitRadial ∘ A n) (p : E4) (nativeX i p) by rfl, hComp,
      ContinuousLinearMap.comp_apply, unitRadial_native_fderiv (hn n p)]
    have hExact : fderiv ℝ (A n) (p : E4) (nativeX i p) = d n p :=
      ambientPolynomial_has_exact_gauge_rows _ hFi hRow p i
    rw [hExact]
    rfl
  have hTan := weak_gauge_rows_are_tangent hF hUnit hD hRow i
  have hEq : (fun p => sm 1 (D i p) - sm (mr 1 (t p)) (F p)) =ᵐ[nativeSigma] D i := by
    filter_upwards [hTan] with p hp
    change (1:ℝ) • D i p - ((1:ℝ)*t p) • F p = D i p
    simp only [show t p = 0 from hp,one_smul,mul_zero,zero_smul,sub_zero]
  refine ⟨fun n => ?_,?_⟩
  · exact ((hLnm n).sub (hRnm n)).ae_eq (Filter.Eventually.of_forall fun p => (hFormula n p).symm)
  · have hs := hLt.sub' (by norm_num : (1:ℝ≥0∞) ≤ 3) hRt
    unfold StrongNativeConvergence at hs ⊢
    convert hs using 1
    funext n
    apply eLpNorm_congr_ae
    filter_upwards [hEq] with p hp
    calc
      B n p - D i p =
          B n p - (sm 1 (D i p) - sm (mr 1 (t p)) (F p)) :=
        congrArg (B n p - ·) hp.symm
      _ = (sm (c n p)) (d n p) - (sm.flip (A n p)) (mr ((fun q => c n q ^ 3) p) (tₙ n p)) -
          ((sm 1) (D i p) - (sm.flip (F p)) (mr 1 (t p))) := by rw [hFormula n p]; rfl


open unitInterval

private theorem close_native_gauge_homotopic (f g : C(S3,S3))
    (h : ∀ p : S3, ‖(f p : E4)-(g p : E4)‖ < 1) : f.Homotopic g := by
  let P (z : I × S3) : E4 := (f z.2 : E4) +
      (z.1 : ℝ) • ((g z.2 : E4) - (f z.2 : E4))
  have hc (k : C(S3,S3)) : Continuous (fun z : I × S3 => (k z.2 : E4)) :=
    continuous_subtype_val.comp (k.continuous.comp continuous_snd)
  have hP : Continuous P := (hc f).add
    ((continuous_subtype_val.comp continuous_fst).smul ((hc g).sub (hc f)))
  have hPnz (z : I × S3) : P z ≠ 0 := by
    intro hz
    have hAdd : (z.1 : ℝ) • ((g z.2 : E4)-(f z.2 : E4)) = -(f z.2 : E4) :=
      eq_neg_of_add_eq_zero_right hz
    have hLen : ‖(z.1 : ℝ) • ((g z.2 : E4)-(f z.2 : E4))‖ < 1 := by
      rw [norm_smul,Real.norm_of_nonneg z.1.2.1]
      calc
        _ ≤ ‖(g z.2 : E4)-(f z.2 : E4)‖ := mul_le_of_le_one_left (norm_nonneg _) z.1.2.2
        _ < 1 := by rw [norm_sub_rev]; exact h z.2
    rw [hAdd,norm_neg,native_unit_norm] at hLen
    exact (lt_irrefl 1) hLen
  have hu : Continuous (fun z : I × S3 => unitRadial (P z)) :=
    (hP.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (hPnz z))).smul hP
  let H : ContinuousMap.Homotopy f g :=
    { toFun := fun z => ⟨unitRadial (P z),mem_sphere_zero_iff_norm.mpr (unitRadial_norm (hPnz z))⟩
      continuous_toFun := hu.subtype_mk _
      map_zero_left := by
        intro p
        apply Subtype.ext
        change unitRadial (P (0,p)) = (f p : E4)
        have h0 : P (0,p) = (f p : E4) := by simp [P]
        rw [h0,unitRadial_on_sphere]
      map_one_left := by
        intro p
        apply Subtype.ext
        change unitRadial (P (1,p)) = (g p : E4)
        have h1 : P (1,p) = (g p : E4) := by
          change (f p : E4) + (1:ℝ) • ((g p:E4)-(f p:E4)) = (g p:E4)
          rw [one_smul]
          abel
        rw [h1,unitRadial_on_sphere] }
  exact ⟨H⟩

open private unique_integral_scalar from
  KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereJacobianGivesItsCanonicalIntegralDegree

private theorem actual_degree_from_L1_approximants
    (center : E4) {r : ℝ} (hr : 0 < r)
    (G : ℕ → E4 → Mat) (O : ℕ → Set E4)
    (f : C(S3,S3)) (fₙ : ℕ → C(S3,S3))
    (hG : ∀ n, IsOpen (O n) ∧ (∀ p : S3, actualAtPhysical center r p ∈ O n) ∧
      ContDiffOn ℝ ∞ (G n) (O n) ∧ (∀ x ∈ O n, G n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hf : ∀ n (p : S3), (fₙ n p : E4) = actualGaugeRead center r (G n) p)
    (hh : ∀ n, f.Homotopic (fₙ n)) {d : S3 → ℝ}
    (hdConv : let dₙ := fun n => actualNativeDensity center r (G n) (fun x => (G n x).conjTranspose);
      StrongNativeConvergence 1 dₙ d) :
    let H := integralSingularHomology 3 S3
    ∃! k : ℤ, integralSingularHomologyMap 3 f = k • (LinearMap.id : H →ₗ[ℤ] H) ∧
      (∫ p : S3, d p ∂nativeSigma) = -(k : ℝ) := by
  intro H
  let dₙ := fun n => actualNativeDensity center r (G n) (fun x => (G n x).conjTranspose)
  have hK (n : ℕ) : Integrable (dₙ n) nativeSigma ∧
      ∃ k : ℤ, integralSingularHomologyMap 3 (fₙ n) = k • (LinearMap.id : H →ₗ[ℤ] H) ∧
        (∫ p : S3, dₙ n p ∂nativeSigma) = -(k : ℝ) := by
    obtain ⟨hOpen,hOn,hCd,hSU⟩ := hG n
    have hInv (x : E4) (hx : x ∈ O n) :
        G n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧ G n x * (G n x).conjTranspose = 1 :=
      ⟨hSU x hx, Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 (hSU x hx)).1⟩
    obtain ⟨f',hf',hR,_,hInt,k,hk,_⟩ :=
      OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.the_same_native_sphere_cubic_reads_the_negative_degree_of_its_actual_gauge
        center r (O n) (G n) (fun x => (G n x).conjTranspose) hOpen hr hOn hCd hInv
    let f'c : C(S3,S3) := ⟨f',hf'.continuous⟩
    have he : f'c = fₙ n := by
      apply ContinuousMap.ext
      intro p
      apply Subtype.ext
      exact (hR p).symm.trans ((hf n p).symm)
    change integralSingularHomologyMap 3 f'c = _ ∧ _ at hk
    rw [he] at hk
    exact ⟨hInt,⟨k,hk⟩⟩
  obtain ⟨_,_,q,_,_⟩ :=
    OriginalQuaternionSphereHasCoherentIntegralOrientation.the_original_quaternion_sphere_has_coherent_integral_orientation
  obtain ⟨_,k,hk0,hkInt⟩ := hK 0
  have hk : integralSingularHomologyMap 3 f = k • (LinearMap.id : H →ₗ[ℤ] H) :=
    (integralSingularHomologyMap_homotopic 3 (hh 0)).trans hk0
  have hConst (n : ℕ) : (∫ p : S3, dₙ n p ∂nativeSigma) = -(k : ℝ) := by
    obtain ⟨_,j,hj,hji⟩ := hK n
    have hj' := (integralSingularHomologyMap_homotopic 3 (hh n)).trans hj
    have hEq : j = k := (unique_integral_scalar q j k hk).mp hj'
    simpa only [hEq] using hji
  have hlim := integral_native_L1 (fun n => (memLp_one_iff_integrable).2 (hK n).1) hdConv
  have hlt : Tendsto (fun n => ∫ p : S3, dₙ n p ∂nativeSigma) atTop (𝓝 (-(k:ℝ))) :=
    tendsto_const_nhds.congr (fun n => (hConst n).symm)
  have hd : (∫ p : S3, d p ∂nativeSigma) = -(k:ℝ) := tendsto_nhds_unique hlim hlt
  refine ⟨k,⟨hk,hd⟩,?_⟩
  intro j hj
  exact (unique_integral_scalar q j k hk).mp hj.1


open private rank_one_oriented_flux corrected orient from
  KnotHolonomy.ProofExecution20261113.OriginalNativeChernIntegralIsItsQuaternionJacobian
open private cubic_scale from
  KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree

private def nativeLinearRows (D : Fin 3 → S3 → E4) (p : S3) : E4 →L[ℝ] E4 :=
  ∑ i : Fin 3, (innerSL ℝ (nativeX i p)).smulRight (D i p)

private theorem nativeLinearRows_apply (D : Fin 3 → S3 → E4) (p : S3) (v : E4) :
    nativeLinearRows D p v = ∑ i : Fin 3, ⟪v,nativeX i p⟫_ℝ • D i p := by
  simp only [nativeLinearRows, _root_.sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  simp_rw [real_inner_comm v]

private theorem native_basis_reconstruct (v : E4) :
    (∑ j : Fin 4, v j • nativeBasis j) = v := by
  simpa only [S4StereographicMetric.basis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.sum_repr v

private theorem native_basis_pair (p : E4) (j : Fin 4) : ⟪p,nativeBasis j⟫_ℝ = p j := by
  simp [S4StereographicMetric.basis, EuclideanSpace.inner_single_right]

private theorem native_corrected_det_normal_first (F : S3 → E4) (D : Fin 3 → S3 → E4) (p : S3) :
    (corrected (nativeUnscaledColumn D p) (p : E4) (F p)).det = normalFirstGaugeJac F D p := by
  let L : E4 →L[ℝ] E4 := nativeLinearRows D p + (innerSL ℝ (p : E4)).smulRight (F p)
  let M : Matrix (Fin 4) (Fin 4) ℝ := corrected (nativeUnscaledColumn D p) p (F p)
  let Q : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => (nativeFrame4 p j) i
  have hL (v : E4) : L v = nativeLinearRows D p v + ⟪(p:E4),v⟫_ℝ • F p := by
    simp only [L,_root_.add_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply]
  have hM (i j : Fin 4) : M i j = (L (nativeBasis j)) i := by
    rw [hL,native_basis_pair, nativeLinearRows_apply]
    simp only [M,corrected,Matrix.of_apply,nativeUnscaledColumn,PiLp.add_apply,PiLp.smul_apply,
      smul_eq_mul, mul_comm ((p : E4) j)]
  have hLP : L (p:E4) = F p := by
    have h0 : nativeLinearRows D p (p:E4)=0 := by
      simp only [nativeLinearRows_apply,native_X_orthogonal,zero_smul,Finset.sum_const_zero]
    rw [hL,h0,real_inner_self_eq_norm_sq,native_unit_norm p]
    simp
  have hLX (j : Fin 3) : L (nativeX j p) = D j p := by
    rw [hL,native_X_orthogonal,zero_smul,add_zero,nativeLinearRows_apply]
    have hf (i : Fin 3) :
        inner ℝ (nativeX j p) (nativeX i p) = if j = i then 1 else 0 := by
      simpa only [OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.the_same_native_X_is_its_actual_positive_frame,
        _root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature.frame3, Fin.succ_inj] using frame_inner p j.succ i.succ
    simp only [hf, ite_smul,one_smul,zero_smul]
    simp
  have hCols (j : Fin 4) : L (nativeFrame4 p j) = (![F p,D 0 p,D 1 p,D 2 p] j : E4) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · change L (nativeFrame4 p 0) = F p
      rwa [frame_first]
    · have hVec (i : Fin 3) : (![D 0 p,D 1 p,D 2 p] i : E4) = D i p := by
        fin_cases i <;> rfl
      change L (nativeFrame3 p i) = (![D 0 p,D 1 p,D 2 p] i : E4)
      rw [hVec, ← OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.the_same_native_X_is_its_actual_positive_frame]
      exact hLX i
  have hProd :
      M * Q = Matrix.of (fun i j : Fin 4 => (![F p,D 0 p,D 1 p,D 2 p] j : E4) i) := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [hM,Q,Matrix.of_apply,mul_comm ((L (nativeBasis _)) i)]
    let P : E4 →L[ℝ] ℝ := EuclideanSpace.proj i
    have h := congrArg (P.comp L) (native_basis_reconstruct (nativeFrame4 p j))
    simp only [map_sum, map_smul, ContinuousLinearMap.comp_apply, smul_eq_mul, hCols] at h
    exact h
  change M.det = _
  rw [← mul_one M.det,
    ← _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.the_same_native_frame_has_its_actual_positive_orientation p,
    ← Matrix.det_mul]
  exact congrArg Matrix.det hProd

private theorem weak_native_density_eq_normal_first (center : E4) {r : ℝ} (hr : 0 < r)
    (g : E4 → Mat) (D : Fin 3 → S3 → E4) (p : S3)
    (hSU : g (actualAtPhysical center r p) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hTan : ∀ i, ⟪actualGaugeRead center r g p, D i p⟫_ℝ = 0) :
    nativeWeakDensity center r g D p = (-1/(2*Real.pi^2)) *
      normalFirstGaugeJac (fun q => actualGaugeRead center r g q) D p := by
  let F (q : S3) := actualGaugeRead center r g q
  let v := nativeUnscaledColumn D p
  let θ := nativeWeakTheta center r g D p
  let c (i j k : Fin 4) := (1/3 : ℂ) * actualRawCube θ i j k
  have hQ := OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates.the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume
  have hF : ‖F p‖ = 1 ∧ actualEncodeQ (F p) = g (actualAtPhysical center r p) :=
    hQ.2.2.1 _ hSU
  have hvorth (j : Fin 4) : ∑ i : Fin 4, F p i * v j i = 0 := by
    have hInner : ⟪F p,v j⟫_ℝ = 0 := by
      simp only [v,nativeUnscaledColumn,inner_sum,real_inner_smul_right]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [show ⟪F p,D k p⟫_ℝ = 0 from hTan k,mul_zero]
    rw [real_inner_comm] at hInner
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial] using hInner
  have hD := rank_one_oriented_flux v (p:E4) (F p) hF.1 hvorth
  rw [native_corrected_det_normal_first F D p] at hD
  have hScale (i : Fin 4) : r • θ i =
      (actualEncodeQ (F p)).conjTranspose * actualEncodeQ (v i) := by
    unfold θ nativeWeakTheta
    rw [hF.2, ← mul_smul_comm, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hC (i j k : Fin 4) :
      r ^ 3 * (c i j k).re = -4 * orient (F p) (v i) (v j) (v k) := by
    have hTrace : (r^3 : ℝ) • actualRawCube θ i j k =
        (-12 : ℂ) * (orient (F p) (v i) (v j) (v k) : ℂ) := by
      rw [← cubic_scale r θ i j k, show (fun l => r • θ l) =
        (fun l => (actualEncodeQ (F p)).conjTranspose * actualEncodeQ (v l)) from funext hScale]
      exact hQ.2.2.2.2.2 (F p) (v i) (v j) (v k) hF.1
    have hRe : r^3 * (actualRawCube θ i j k).re =
        -12 * orient (F p) (v i) (v j) (v k) := by
      simpa [Complex.real_smul, ← Complex.ofReal_pow, Complex.mul_re] using congrArg Complex.re hTrace
    change r^3 * (((1/3:ℂ) * actualRawCube θ i j k).re) = _
    rw [show (1/3:ℂ) = ((1/3:ℝ):ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero]
    linear_combination (1/3:ℝ) * hRe
  dsimp only [nativeWeakDensity]
  rw [Fin.sum_univ_four]
  change r ^ 3 * ((p : E4) 0 * (c 1 2 3).re + (p : E4) 1 * (-c 0 2 3).re +
        (p : E4) 2 * (c 0 1 3).re + (p : E4) 3 * (-c 0 1 2).re) /
        (8 * Real.pi^2) = (-1/(2*Real.pi^2))*normalFirstGaugeJac F D p
  simp only [Complex.neg_re]
  have hs : r^3 * ((p : E4) 0 * (c 1 2 3).re + (p : E4) 1 * (-(c 0 2 3).re) +
       (p : E4) 2 * (c 0 1 3).re + (p : E4) 3 * (-(c 0 1 2).re)) = -4 * normalFirstGaugeJac F D p := by
    rw [hD]
    linear_combination (p : E4) 0 * hC 1 2 3 - (p : E4) 1 * hC 0 2 3 +
      (p : E4) 2 * hC 0 1 3 - (p : E4) 3 * hC 0 1 2
  rw [hs]
  field_simp [Real.pi_ne_zero]
  ring


private theorem unnormalized_native_nonzero_on_puncture (A : E4 → E4)
    (hnz : ∀ p : S3, A p ≠ 0) (x : E4) (hx : x ≠ 0) :
    A (unitRadial x) ≠ 0 :=
  hnz ⟨unitRadial x,mem_sphere_zero_iff_norm.mpr (unitRadial_norm hx)⟩

private theorem native_unit_normalize_smoothAt {x : E4} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ unitRadial x :=
  (unitRadial_contDiffOn x hx).contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)

private theorem ambientGauge_native_read_smooth (A : E4 → E4)
    (hA : ContDiff ℝ ∞ A) (hnz : ∀ p : S3, A p ≠ 0) :
    ContDiffOn ℝ ∞ ((unitRadial ∘ A) ∘ unitRadial) ({0}ᶜ : Set E4) := by
  have hA' : ContDiffOn ℝ ∞ (A ∘ unitRadial) ({0}ᶜ : Set E4) :=
    (hA.contDiffOn : ContDiffOn ℝ ∞ A univ).comp unitRadial_contDiffOn (fun _ _ => mem_univ _)
  exact unitRadial_contDiffOn.comp hA' (fun x hx =>
    unnormalized_native_nonzero_on_puncture A hnz x hx)

private theorem ambientGauge_exact_native_columns (center : E4) {r : ℝ} (hr : 0 < r)
    (A : E4 → E4) (hA : ContDiff ℝ ∞ A) (hnz : ∀ p : S3, A p ≠ 0) (p : S3) :
    let G := ambientGaugeFromNativeAverage center r A
    let D := fun (i : Fin 3) (q : S3) =>
      fderiv ℝ (unitRadial ∘ A) (q : E4) (nativeX i q)
    (∀ i, fderiv ℝ (actualGaugeRead center r G) (p : E4) (nativeX i p) = D i p) ∧
      (∀ j : Fin 4, fderiv ℝ G (actualAtPhysical center r p) (nativeBasis j) =
        r⁻¹ • actualEncodeQ (nativeUnscaledColumn D p j)) := by
  intro G D
  let U : E4 → E4 := (unitRadial ∘ A) ∘ unitRadial
  let L := fderiv ℝ (unitRadial ∘ A) (p : E4)
  have hp : (p : E4) ≠ 0 := norm_ne_zero_iff.mp (by rw [native_unit_norm p]; exact one_ne_zero)
  have hAp : DifferentiableAt ℝ (unitRadial ∘ A) (p : E4) :=
    ((native_unit_normalize_smoothAt (hnz p)).comp (p : E4) (hA.contDiffAt)).differentiableAt (by simp)
  have hDom := (native_unit_normalize_smoothAt hp).differentiableAt (by simp)
  have hAp' : HasFDerivAt (unitRadial ∘ A) L (unitRadial (p : E4)) := by
    rw [unitRadial_on_sphere p]
    exact hAp.hasFDerivAt
  have hU : HasFDerivAt U (L.comp (fderiv ℝ unitRadial (p : E4))) (p : E4) :=
    hAp'.comp (p : E4) hDom.hasFDerivAt
  have hR : actualGaugeRead center r G = U := ambientGaugeFromNativeAverage_on_physical center hr A
  constructor
  · intro i
    rw [hR,hU.fderiv,ContinuousLinearMap.comp_apply,unitRadial_native_fderiv_on_X]
  · intro j
    let y := actualAtPhysical center r (p : E4)
    let R := physicalToNative center r
    have hy : R y = (p : E4) := physicalToNative_actual center hr p
    have hP : HasFDerivAt U (L.comp (fderiv ℝ unitRadial (p : E4))) (R y) := by
      rw [hy]
      exact hU
    have hPull := hP.comp y (physicalToNative_deriv center y r)
    have hQ := OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates.the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume
    have hEn : ContDiff ℝ ∞ (actualEncodeQ : E4 → Mat) := hQ.2.2.2.1
    have hDerEn (x v : E4) : fderiv ℝ actualEncodeQ x v = actualEncodeQ v :=
      hQ.2.2.2.2.1 x v
    have hFull := (hEn.differentiable (by simp) ((U ∘ R) y)).hasFDerivAt.comp y hPull
    have hGF : G = actualEncodeQ ∘ (U ∘ R) := rfl
    change fderiv ℝ G y (nativeBasis j) = _
    rw [hGF]
    have hh := congrArg (fun L' : E4 →L[ℝ] Mat => L' (nativeBasis j)) hFull.fderiv
    refine hh.trans ?_
    change fderiv ℝ actualEncodeQ ((U ∘ R) y)
      (L (fderiv ℝ unitRadial (p:E4) (r⁻¹ • nativeBasis j))) = _
    simp only [hDerEn,map_smul]
    have hScalar (s : ℝ) (w : E4) : actualEncodeQ (s • w) = s • actualEncodeQ w := by
      rw [← hDerEn 0 (s • w),map_smul,hDerEn]
    have hProj : L (fderiv ℝ unitRadial (p:E4) (nativeBasis j)) =
        nativeUnscaledColumn D p j := by
      rw [unitRadial_native_fderiv_decompose, map_sum]
      simp only [nativeUnscaledColumn,map_smul,L,D]
    rw [hProj,hScalar]

private theorem ambientGauge_exact_native_density (center : E4) {r : ℝ} (hr : 0 < r)
    (A : E4 → E4) (hA : ContDiff ℝ ∞ A) (hnz : ∀ p : S3, A p ≠ 0) (p : S3) :
    let G := ambientGaugeFromNativeAverage center r A
    let D := fun (i : Fin 3) (q : S3) =>
      fderiv ℝ (unitRadial ∘ A) (q : E4) (nativeX i q)
    actualNativeDensity center r G (fun x => (G x).conjTranspose) p =
      nativeWeakDensity center r G D p := by
  intro G D
  have hCols := (ambientGauge_exact_native_columns center hr A hA hnz p).2
  change ∀ j : Fin 4, fderiv ℝ G (actualAtPhysical center r p) (nativeBasis j) =
    r⁻¹ • actualEncodeQ (nativeUnscaledColumn D p j) at hCols
  have hTheta :
      _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.theta
        G (fun x => (G x).conjTranspose) (actualAtPhysical center r p) =
      nativeWeakTheta center r G D p := by
    funext j
    change (G (actualAtPhysical center r p)).conjTranspose *
      (fderiv ℝ G (actualAtPhysical center r p) (nativeBasis j)) =
      (G (actualAtPhysical center r p)).conjTranspose *
      (r⁻¹ • actualEncodeQ (nativeUnscaledColumn D p j))
    rw [hCols j]
  simp only [_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.nativeDensity,
    _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.cubic,
    nativeWeakDensity,hTheta]

open private tangent from
  KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree

private theorem ambientGauge_actual_rows_tangent (center : E4) {r : ℝ} (hr : 0 < r)
    (A : E4 → E4) (hA : ContDiff ℝ ∞ A) (hnz : ∀ p : S3, A p ≠ 0) (p : S3) (i : Fin 3) :
    let G := ambientGaugeFromNativeAverage center r A
    let D := fun (i : Fin 3) (q : S3) =>
      fderiv ℝ (unitRadial ∘ A) (q : E4) (nativeX i q)
    ⟪actualGaugeRead center r G p, D i p⟫_ℝ = 0 := by
  intro G D
  let V := (unitRadial ∘ A) ∘ unitRadial
  have hSmooth := ambientGauge_native_read_smooth A hA hnz
  have hp : (p : E4) ≠ 0 := norm_ne_zero_iff.mp (by rw [native_unit_norm p]; exact one_ne_zero)
  have hUnit (x : E4) (hx : x ∈ ({0}ᶜ : Set E4)) : ‖V x‖ = 1 :=
    unitRadial_norm (unnormalized_native_nonzero_on_puncture A hnz x hx)
  have h := tangent isClosed_singleton.isOpen_compl hSmooth hUnit hp (nativeX i p)
  have hR : actualGaugeRead center r G = V := ambientGaugeFromNativeAverage_on_physical center hr A
  have hC := (ambientGauge_exact_native_columns center hr A hA hnz p).1 i
  change fderiv ℝ (actualGaugeRead center r G) (p:E4) (nativeX i p) = D i p at hC
  rw [hR] at hC
  rw [hR,← hC]
  rw [real_inner_comm]
  simpa only [V,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,star_trivial] using h


/-- The actual weak upstairs gauge period on the same physical round sphere,
not a claim that a nonlinear Coulomb gauge or an H² representative exists. -/
theorem the_same_original_weak_sphere_gauge_cubic_reads_its_actual_negative_degree :
    ExpectedWholeB2767 := by
  intro center r g D hr hContinuous hSU hDM hRow d H
  let F (p : S3) := actualGaugeRead center r g p
  have hPhysical : Continuous (fun p : S3 => actualAtPhysical center r p) := by
    change Continuous (fun p : S3 => center + r • (p : E4))
    exact continuous_const.add (continuous_subtype_val.const_smul r)
  have hPulled : Continuous (fun p : S3 => g (actualAtPhysical center r p)) := by
    rw [← continuousOn_univ]
    exact hContinuous.comp hPhysical.continuousOn (fun p _ => mem_image_of_mem _ p.property)
  have hF : Continuous F := quaternionReadCont.comp hPulled
  have hQ := OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates.the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume
  have hUnit (p : S3) : ‖F p‖ = 1 := (hQ.2.2.1 _ (hSU p)).1
  have hFi : Integrable F nativeSigma := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨N,hN⟩ := native_kernel_eventually_nonzero hF hUnit
  let A (n : ℕ) := ambientKernelExtension (N+n) F
  let G (n : ℕ) := ambientGaugeFromNativeAverage center r (A n)
  let O (_ : ℕ) : Set E4 := {center}ᶜ
  let Fₙ (n : ℕ) (p : S3) := unitRadial (A n p)
  let Dₙ (n : ℕ) (i : Fin 3) (p : S3) :=
    fderiv ℝ (unitRadial ∘ A n) (p : E4) (nativeX i p)
  have hACd (n : ℕ) : ContDiff ℝ ∞ (A n) := ambientKernelExtension_contDiff _ hFi
  have hAnz (n : ℕ) (p : S3) : A n p ≠ 0 := (hN n p).2
  have hFnc (n : ℕ) : Continuous (Fₙ n) := by
    have hAc : Continuous (fun p : S3 => A n p) := (hACd n).continuous.comp continuous_subtype_val
    exact (hAc.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (hAnz n p))).smul hAc
  have hShell (n : ℕ) : IsOpen (O n) ∧ (∀ p : S3, actualAtPhysical center r p ∈ O n) ∧
      ContDiffOn ℝ ∞ (G n) (O n) ∧
      (∀ x ∈ O n, G n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
    ambientGaugeFromNativeAverage_actual_shell center hr (A n) (hACd n) (hAnz n)
  have hRead (n : ℕ) (p : S3) : actualGaugeRead center r (G n) p = Fₙ n p := by
    have h := congrFun (ambientGaugeFromNativeAverage_on_physical center hr (A n)) (p:E4)
    simpa only [Function.comp_apply, Fₙ, unitRadial_on_sphere] using h
  have hUnif : TendstoUniformly Fₙ F atTop :=
    normalizing_native_uniform_limit hF hUnit N hAnz
  obtain ⟨hFnM,hFM,hFnT⟩ := strong_infinity_of_uniform hFnc hF hUnif
  have hDₙ (i : Fin 3) : (∀ n, MemLp (Dₙ n i) 3 nativeSigma) ∧
      StrongNativeConvergence 3 (fun n => Dₙ n i) (D i) :=
    normalized_native_derivative_strong hF hUnit hDM hRow N hAnz i
  let f : C(S3,S3) := ⟨fun p => ⟨F p,mem_sphere_zero_iff_norm.mpr (hUnit p)⟩,hF.subtype_mk _⟩
  let fₙ (n : ℕ) : C(S3,S3) :=
    ⟨fun p => ⟨Fₙ n p,mem_sphere_zero_iff_norm.mpr (unitRadial_norm (hAnz n p))⟩,
      (hFnc n).subtype_mk _⟩
  have hHom (n : ℕ) : f.Homotopic (fₙ n) := by
    apply close_native_gauge_homotopic
    intro p
    change ‖F p-Fₙ n p‖ < 1
    rw [norm_sub_rev]
    exact (normalize_error_against_a_unit (hAnz n p) (hUnit p)).trans_lt (by
      have h := (hN n p).1
      change ‖A n p-F p‖ < 1/4 at h
      linarith)
  let scaled : ℝ →L[ℝ] ℝ := (-1/(2*Real.pi^2) : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hTan : ∀ᵐ p ∂nativeSigma, ∀ i, ⟪F p, D i p⟫_ℝ = 0 :=
    (ae_all_iff).2 (fun i => weak_gauge_rows_are_tangent hF hUnit hDM hRow i)
  have hWeak : d =ᵐ[nativeSigma] (fun p => scaled (normalFirstGaugeJac F D p)) := by
    filter_upwards [hTan] with p hp
    exact weak_native_density_eq_normal_first center hr g D p (hSU p) hp
  let dₙ (n : ℕ) := actualNativeDensity center r (G n) (fun x => (G n x).conjTranspose)
  have hSmoothD (n : ℕ) (p : S3) : dₙ n p = scaled (normalFirstGaugeJac (Fₙ n) (Dₙ n) p) := by
    have hδ := ambientGauge_exact_native_density center hr (A n) (hACd n) (hAnz n) p
    change dₙ n p = nativeWeakDensity center r (G n) (Dₙ n) p at hδ
    rw [hδ]
    have hs := (hShell n).2.2.2 _ ((hShell n).2.1 p)
    have ht := fun i => ambientGauge_actual_rows_tangent center hr (A n) (hACd n) (hAnz n) p i
    have hw := weak_native_density_eq_normal_first center hr (G n) (Dₙ n) p hs ht
    simpa only [hRead,scaled,_root_.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul] using hw
  obtain ⟨hJacM,hJac,hJacT⟩ := normalFirstGaugeJac_strong hFnM hFM hFnT
    (fun i => (hDₙ i).1) hDM (fun i => (hDₙ i).2)
  let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  obtain ⟨_,hScaled,hScaledT⟩ := strong_native_clm scaled hJacM hJac hJacT
  have hdInt : Integrable d nativeSigma := (memLp_one_iff_integrable).1 (hScaled.ae_eq hWeak.symm)
  have hdT : StrongNativeConvergence 1 dₙ d := by
    unfold StrongNativeConvergence at hScaledT ⊢
    convert hScaledT using 1
    funext n
    apply eLpNorm_congr_ae
    filter_upwards [hWeak] with p hp
    rw [hSmoothD n p,hp]
  have hDegree := actual_degree_from_L1_approximants center hr G O f fₙ hShell
    (fun n p => (hRead n p).symm) hHom hdT
  refine ⟨f,G,O,fₙ,fun p => rfl,?_,?_,?_,hdInt,hdT,hDegree⟩
  · intro n
    obtain ⟨h0,h1,h2,h3⟩ := hShell n
    exact ⟨h0,h1,h2,h3,fun p => (hRead n p).symm,hHom n⟩
  · simp_rw [hRead]
    exact hUnif
  · intro i
    have he (n : ℕ) (p : S3) :
        fderiv ℝ (actualGaugeRead center r (G n)) (p : E4) (nativeX i p) = Dₙ n i p :=
      (ambientGauge_exact_native_columns center hr (A n) (hACd n) (hAnz n) p).1 i
    simp_rw [he]
    exact (hDₙ i).2


end KnotHolonomy.ProofExecution20261113.OriginalNativeWeakSphereGaugeCubicReadsItsActualIntegralDegree
