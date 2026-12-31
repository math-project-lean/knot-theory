
import KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section
open Set Filter MeasureTheory Metric Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity
open OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate
open OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature (frame4)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open KnotHolonomy.Dots.Development.SphereIntegration (sphereSurfaceMeasure radialDirection
  radialDirection_pos_smul radialDirection_coe_of_ne_zero sphereSurfaceMeasure_map_orthogonal
  sphereSurfaceMeasure_eq_toSphere)
open scoped BigOperators InnerProductSpace Manifold ContDiff ENNReal NNReal _root_.Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereWeakCoulombHasItsActualPolynomialApproximation

open private native_unit_norm native_X_orthogonal sphereCurveAmbient sphereCurveAmbient_zero
  sphereCurveAmbient_deriv from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity
open private ref from KnotHolonomy.ProofExecution20261113.OriginalSameSphereExactGaugeTransgressionVanishes
open private actual_frame_vector_expansion lintegral_norm_power_eq_lp_power from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
local instance : CompactSpace S3 :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E4) 1)

private abbrev σ : Measure S3 := sphereSurfaceMeasure

private def rawKernel (n : ℕ) (x y : E4) : ℝ := (1 + ⟪x,y⟫_ℝ)^n

private theorem kernel_symm (n : ℕ) (x y : E4) : rawKernel n x y = rawKernel n y x := by
  rw [rawKernel, rawKernel, real_inner_comm x y]

private theorem kernel_base_eq_dist (p q : S3) :
    1 + ⟪(p:E4),(q:E4)⟫_ℝ = 2 - dist p q ^ 2 / 2 := by
  change _ = 2 - ‖(p:E4) - (q:E4)‖ ^ 2 / 2
  rw [norm_sub_sq_real, native_unit_norm p, native_unit_norm q]
  ring

private theorem kernel_nonneg (n : ℕ) (p q : S3) : 0 ≤ rawKernel n p q := by
  have h := abs_real_inner_le_norm (p:E4) (q:E4)
  rw [native_unit_norm p, native_unit_norm q, mul_one] at h
  exact pow_nonneg (by linarith [(abs_le.mp h).1]) n

private theorem kernel_continuous (n : ℕ) :
    Continuous (fun pq : S3 × S3 => rawKernel n (pq.1 : E4) (pq.2 : E4)) := by
  exact (continuous_const.add
    ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd))).pow n

private theorem X_skew_on_native_ambient (i : Fin 3) (x y : E4) :
    ⟪X i x,y⟫_ℝ = -⟪x,X i y⟫_ℝ := by
  have hDiag (z : E4) : ⟪z,X i z⟫_ℝ = 0 := by
    by_cases hz : z = 0
    · simp [hz]
    · let p := radialDirection z
      have heq : ‖z‖ • (p : E4) = z := by
        dsimp [p]
        rw [radialDirection_coe_of_ne_zero hz, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
      have lift : ⟪‖z‖ • (p : E4), X i (‖z‖ • (p : E4))⟫_ℝ = 0 := by
        rw [map_smul, real_inner_smul_left, real_inner_smul_right,
          native_X_orthogonal p i, mul_zero, mul_zero]
      rw [heq] at lift
      exact lift
  have h := hDiag (x+y)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    hDiag x, hDiag y, zero_add, add_zero] at h
  rw [real_inner_comm (X i x) y] at h
  linarith

private theorem native_isometry_exists (p q : S3) :
    ∃ L : E4 ≃ₗᵢ[ℝ] E4, L.unitSphereIsometryEquiv p = q := by
  let u : E4 := (p:E4)+(q:E4)
  refine ⟨ref u, ?_⟩
  apply Subtype.ext
  change ref u (p:E4) = q
  rw [ref, Submodule.reflection_singleton_apply]
  by_cases hu : u = 0
  · have hpq : -(p:E4) = (q:E4) := by
      calc
        -(p:E4) = -(p:E4)+u := by rw [hu, add_zero]
        _ = q := by dsimp [u]; abel
    simp [hu, hpq]
  · have hp : ⟪(p:E4),(p:E4)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, native_unit_norm]
      norm_num
    have hq : ⟪(q:E4),(q:E4)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, native_unit_norm]
      norm_num
    have hNum : ⟪u,(p:E4)⟫_ℝ * 2 = ‖u‖^2 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp [u]
      rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right, hp, hq,
        real_inner_comm (q:E4) (p:E4)]
      ring
    have hDen : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hu)
    have hCoef : ⟪u,(p:E4)⟫_ℝ / ‖u‖ ^ 2 = 1/2 := by
      apply (div_eq_iff hDen).2
      linarith
    norm_num [hCoef, two_nsmul, ← add_smul, ← two_mul, u]

private def normalizer (n : ℕ) (p : S3) : ℝ :=
  ∫ q : S3, rawKernel n p q ∂σ

private theorem normalizer_independent (n : ℕ) (p q : S3) :
    normalizer n p = normalizer n q := by
  obtain ⟨L,hL⟩ := native_isometry_exists p q
  have hMeas := (L.unitSphereIsometryEquiv.continuous).measurable
  have hG : Continuous (fun b : S3 => rawKernel n q b) :=
    (kernel_continuous n).comp (continuous_const.prodMk continuous_id)
  have hs (x : S3) : rawKernel n p x = rawKernel n q (L.unitSphereIsometryEquiv x) := by
    rw [← hL]
    simp only [rawKernel, LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
    rw [LinearIsometryEquiv.inner_map_map]
  unfold normalizer
  simp_rw [hs]
  calc
    (∫ x : S3, rawKernel n q (L.unitSphereIsometryEquiv x) ∂σ) =
        ∫ x : S3, rawKernel n q x ∂Measure.map L.unitSphereIsometryEquiv σ :=
      (integral_map_of_stronglyMeasurable hMeas hG.stronglyMeasurable).symm
    _ = _ := by rw [sphereSurfaceMeasure_map_orthogonal]

local instance : Measure.IsOpenPosMeasure σ := by
  change Measure.IsOpenPosMeasure sphereSurfaceMeasure
  rw [sphereSurfaceMeasure_eq_toSphere]
  infer_instance

private theorem native_cap_has_positive_mass (p : S3) {r : ℝ} (hr : 0 < r) :
    0 < σ (Metric.ball p r) :=
  isOpen_ball.measure_pos σ ⟨p, mem_ball_self hr⟩

private theorem normalizer_pos (n : ℕ) (p : S3) : 0 < normalizer n p := by
  have hc : Continuous (fun q : S3 => rawKernel n p q) :=
    (kernel_continuous n).comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun q : S3 => rawKernel n p q) σ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply (integral_pos_iff_support_of_nonneg (kernel_nonneg n p) hi).2
  have ho : IsOpen (Function.support (fun q : S3 => rawKernel n p q)) :=
    isOpen_ne.preimage hc
  have hp : rawKernel n p p ≠ 0 := by
    rw [rawKernel, real_inner_self_eq_norm_sq, native_unit_norm]
    exact pow_ne_zero _ (by norm_num)
  exact ho.measure_pos σ ⟨p,hp⟩


private def fixedPoint : S3 := radialDirection (0 : E4)

private def mass (n : ℕ) : ℝ := normalizer n fixedPoint

private theorem mass_pos (n : ℕ) : 0 < mass n :=
  normalizer_pos n fixedPoint

private def normalizedKernel (n : ℕ) (p q : S3) : ℝ :=
  (mass n)⁻¹ * rawKernel n p q

private theorem normalizedKernel_nonneg (n : ℕ) (p q : S3) :
    0 ≤ normalizedKernel n p q :=
  mul_nonneg (inv_nonneg.2 (mass_pos n).le) (kernel_nonneg n p q)

private theorem normalizedKernel_symm (n : ℕ) (p q : S3) :
    normalizedKernel n p q = normalizedKernel n q p := by
  simp only [normalizedKernel, kernel_symm n (p : E4) (q : E4)]

private theorem normalizedKernel_row_mass (n : ℕ) (p : S3) :
    (∫ q : S3, normalizedKernel n p q ∂σ) = 1 := by
  simp_rw [normalizedKernel]
  rw [integral_const_mul]
  change (mass n)⁻¹ * normalizer n p = 1
  rw [normalizer_independent n p fixedPoint]
  exact inv_mul_cancel₀ (mass_pos n).ne'

private theorem normalizedKernel_column_mass (n : ℕ) (q : S3) :
    (∫ p : S3, normalizedKernel n p q ∂σ) = 1 := by
  simp_rw [fun p : S3 => normalizedKernel_symm n p q]
  exact normalizedKernel_row_mass n q

/-- Applying the same polynomial kernel to the original coefficients,
without changing either the adjoint space or the physical spherical measure. -/
def average (n : ℕ) (f : S3 → V) (p : S3) : V :=
  ∫ q : S3, normalizedKernel n p q • f q ∂σ

/-- These are weak derivatives for the same ordered round Xi of B2745,
tested against the actual smooth real restrictions on the same native sphere. -/
def HasNativeWeakRows (b : Fin 3 → S3 → V) (D : Fin 3 → Fin 3 → S3 → V) : Prop :=
  ∀ (i j : Fin 3) (φ : E4 → ℝ), ContDiff ℝ ∞ φ →
    (∫ p : S3, φ p • D i j p ∂σ) =
      -(∫ p : S3, (fderiv ℝ φ (p:E4) (X i p)) • b j p ∂σ)

def IsNativeWeakCoclosed (b : Fin 3 → S3 → V) : Prop :=
  ∀ (φ : E4 → ℝ), ContDiff ℝ ∞ φ →
    (∑ i : Fin 3, ∫ p : S3, (fderiv ℝ φ (p:E4) (X i p)) • b i p ∂σ) = 0

def weakRoundNabla (b : Fin 3 → S3 → V) (D : Fin 3 → Fin 3 → S3 → V) (p : S3) (i j : Fin 3) : V :=
  D i j p - epsAct (fun k => b k p) i j

def weakRoundCurvature (b : Fin 3 → S3 → V) (D : Fin 3 → Fin 3 → S3 → V) (p : S3) (i j : Fin 3) : V :=
  weakRoundNabla b D p i j - weakRoundNabla b D p j i + bracket (b i p) (b j p)

def weakRoundEnergy (b : Fin 3 → S3 → V) (D : Fin 3 → Fin 3 → S3 → V) : ℝ :=
  ∫ p : S3, (∑ i : Fin 3, ∑ j : Fin 3, ‖weakRoundNabla b D p i j‖^2) +
    (∑ j : Fin 3, ‖b j p‖^2) ∂σ

def weakCurvatureEnergy (b : Fin 3 → S3 → V) (D : Fin 3 → Fin 3 → S3 → V) : ℝ :=
  ∫ p : S3, (1/2:ℝ)*∑ i : Fin 3, ∑ j : Fin 3, ‖weakRoundCurvature b D p i j‖^2 ∂σ

def StrongNativeLp (r : ℝ≥0∞) (f : ℕ → S3 → V) (g : S3 → V) : Prop :=
  Tendsto (fun n => eLpNorm (fun p => f n p - g p) r σ) atTop (𝓝 0)

def ExpectedWholeB2754 : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ (b : Fin 3 → S3 → V) (D : Fin 3 → Fin 3 → S3 → V),
    (∀ j, MemLp (b j) 2 σ) → (∀ i j, MemLp (D i j) 2 σ) →
    HasNativeWeakRows b D → IsNativeWeakCoclosed b →
    let a := fun n j => average n (b j)
    (∀ n j, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (a n j)) ∧
    (∀ n p, ∑ i : Fin 3, sphereNabla (a n) p i i = 0) ∧
    (∀ j, StrongNativeLp 2 (fun n => a n j) (b j) ∧
      MemLp (b j) 4 σ ∧ StrongNativeLp 4 (fun n => a n j) (b j)) ∧
    (∀ i j, StrongNativeLp 2 (fun n p => sphereNabla (a n) p i j) (fun p => weakRoundNabla b D p i j)) ∧
    (∀ i j, StrongNativeLp 2 (fun n p => nativeCurvature (a n) p i j) (fun p => weakRoundCurvature b D p i j)) ∧
    (nativeOneFormL4Mass b ≤ η → weakRoundEnergy b D ≤ 4 * weakCurvatureEnergy b D)


private theorem rawKernel_integrable_right (n : ℕ) (p : S3) :
    Integrable (fun q : S3 => rawKernel n p q) σ := by
  have h : Continuous (fun q : S3 => rawKernel n p q) :=
    (kernel_continuous n).comp (continuous_const.prodMk continuous_id)
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem normalizedKernel_continuous (n : ℕ) :
    Continuous (fun pq : S3 × S3 => normalizedKernel n pq.1 pq.2) :=
  continuous_const.mul (kernel_continuous n)

private theorem normalizedKernel_integrable_right (n : ℕ) (p : S3) :
    Integrable (fun q : S3 => normalizedKernel n p q) σ :=
  (rawKernel_integrable_right n p).const_mul _

private theorem capMeasureReal_pos (p : S3) {r : ℝ} (hr : 0 < r) :
    0 < σ.real (Metric.ball p r) :=
  ENNReal.toReal_pos (native_cap_has_positive_mass p hr).ne' (measure_ne_top σ _)

private theorem rawKernel_tail_le (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (p q : S3) (hout : q ∉ Metric.ball p δ) :
    rawKernel n p q ≤ (2 - δ^2/2)^n := by
  have hd : δ ≤ dist p q := by
    rwa [Metric.mem_ball, dist_comm, not_lt] at hout
  have hsq : δ^2 ≤ dist p q ^ 2 :=
    (sq_le_sq₀ hδ.le (show 0 ≤ dist p q from dist_nonneg)).2 hd
  rw [rawKernel, kernel_base_eq_dist]
  exact pow_le_pow_left₀ (by
    have hab := abs_real_inner_le_norm (p:E4) (q:E4)
    rw [native_unit_norm p, native_unit_norm q, mul_one] at hab
    rw [← kernel_base_eq_dist]
    linarith [(abs_le.mp hab).1]) (by linarith) n

private theorem normalizer_lower_cap (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    σ.real (Metric.ball fixedPoint (δ/2)) * (2 - (δ/2)^2/2)^n ≤ mass n := by
  let cap := Metric.ball fixedPoint (δ/2)
  let A : ℝ := (2 - (δ/2)^2/2)^n
  have hInt : Integrable (cap.indicator fun _ : S3 => A) σ :=
    (integrable_const A).indicator measurableSet_ball
  have hIneq : ∀ q : S3, (cap.indicator fun _ : S3 => A) q ≤ rawKernel n fixedPoint q := by
    intro q
    by_cases hq : q ∈ cap
    · have hd : dist fixedPoint q ≤ δ/2 := by
        simpa only [cap, Metric.mem_ball, dist_comm] using (le_of_lt hq)
      have hsq : dist fixedPoint q ^ 2 ≤ (δ/2)^2 :=
        (sq_le_sq₀ dist_nonneg (by positivity)).2 hd
      rw [Set.indicator_of_mem hq, rawKernel, kernel_base_eq_dist]
      have hBase : 0 ≤ 2 - (δ/2)^2/2 := by
        have h2 : (δ/2)^2 ≤ (1/2:ℝ)^2 := (sq_le_sq₀ (by positivity) (by norm_num)).2 (by linarith)
        nlinarith
      exact pow_le_pow_left₀ hBase (by linarith) n
    · rw [Set.indicator_of_notMem hq]
      exact kernel_nonneg n fixedPoint q
  have h := integral_mono hInt (rawKernel_integrable_right n fixedPoint) hIneq
  rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul] at h
  exact h

private theorem normalizedKernel_tail_bound (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (p : S3) :
    (∫ q in (Metric.ball p δ)ᶜ, normalizedKernel n p q ∂σ) ≤
      (σ.real univ / σ.real (Metric.ball fixedPoint (δ/2))) *
        ((2-δ^2/2)/(2-(δ/2)^2/2))^n := by
  let P := σ.real (Metric.ball fixedPoint (δ/2))
  let A := 2-δ^2/2
  let B := 2-(δ/2)^2/2
  have hA : 0 ≤ A := by
    have h := (sq_le_sq₀ hδ.le (by norm_num : 0 ≤ (1:ℝ))).2 hδ'.le
    dsimp [A]
    nlinarith
  have hB : 0 < B := by
    have h := (sq_le_sq₀ (show 0 ≤ δ/2 by positivity) (by norm_num : 0 ≤ (1/2:ℝ))).2 (by linarith)
    dsimp [B]
    nlinarith
  have hP : 0 < P := capMeasureReal_pos fixedPoint (by positivity)
  have hNZ : 0 < mass n := mass_pos n
  have hDen : P*B^n ≤ mass n := normalizer_lower_cap n hδ hδ'
  let U := (Metric.ball p δ)ᶜ
  have hInt : Integrable (fun q : S3 => normalizedKernel n p q) (σ.restrict U) :=
    (normalizedKernel_integrable_right n p).restrict
  have hIneq : ∀ᵐ q : S3 ∂σ.restrict U, normalizedKernel n p q ≤ (mass n)⁻¹*A^n :=
    (ae_restrict_mem measurableSet_ball.compl).mono fun q hq =>
      mul_le_mul_of_nonneg_left (rawKernel_tail_le n hδ p q hq) (inv_nonneg.2 hNZ.le)
  calc
    _ ≤ ∫ _q : S3, (mass n)⁻¹*A^n ∂σ.restrict U := integral_mono_ae hInt (integrable_const _) hIneq
    _ = σ.real U * ((mass n)⁻¹*A^n) := by rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
    _ ≤ σ.real univ * ((P*B^n)⁻¹*A^n) := by
      have hU : σ.real U ≤ σ.real univ := measureReal_mono (Set.subset_univ U)
      have hI : (mass n)⁻¹ ≤ (P*B^n)⁻¹ := inv_anti₀ (mul_pos hP (pow_pos hB _)) hDen
      exact mul_le_mul hU (mul_le_mul_of_nonneg_right hI (pow_nonneg hA _))
        (mul_nonneg (inv_nonneg.2 hNZ.le) (pow_nonneg hA _)) measureReal_nonneg
    _ = _ := by
      change σ.real univ * ((P*B^n)⁻¹*A^n) = (σ.real univ/P) * (A/B)^n
      rw [_root_.mul_inv_rev, div_pow, div_eq_mul_inv (σ.real univ) P, div_eq_mul_inv (A^n) (B^n)]
      ring


private theorem rawKernel_smooth_right (n : ℕ) (p : E4) :
    ContDiff ℝ ∞ (rawKernel n p) := by
  have h : ContDiff ℝ ∞ (fun x : E4 => ⟪p,x⟫_ℝ) := (innerSL ℝ p).contDiff
  exact (contDiff_const.add h).pow n

private theorem weight_smul_integrable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : S3 → Y} (hf : Integrable f σ)
    {w : S3 → ℝ} (hw : Continuous w) : Integrable (fun q => w q • f q) σ := by
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hw.norm.continuousOn
  refine (hf.norm.const_mul C).mono' (hw.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  filter_upwards [] with q
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC ⟨q, mem_univ _, rfl⟩) (norm_nonneg _)

private def coord (i : Fin 4) (x : E4) : ℝ := ⟪frame4 fixedPoint i,x⟫_ℝ

private theorem coord_contDiff (i : Fin 4) : ContDiff ℝ ∞ (coord i) :=
  (innerSL ℝ (frame4 fixedPoint i)).contDiff

private theorem coord_read_inner (x y : E4) :
    ⟪x,y⟫_ℝ = ∑ i : Fin 4, coord i x * coord i y := by
  calc
    _ = ⟪x,∑ i : Fin 4, coord i y • frame4 fixedPoint i⟫_ℝ :=
      congrArg (fun v : E4 => ⟪x,v⟫_ℝ) (actual_frame_vector_expansion fixedPoint y).symm
    _ = _ := by
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [real_inner_smul_right, real_inner_comm (frame4 fixedPoint i) x]
      change coord i y * coord i x = _
      exact mul_comm _ _

private def rawAverage (n : ℕ) (f : S3 → V) (x : E4) : V :=
  ∫ q : S3, rawKernel n x q • f q ∂σ

private theorem rawAverage_zero (f : S3 → V) :
    rawAverage 0 f = fun _ : E4 => ∫ q : S3, f q ∂σ := by
  funext x
  simp [rawAverage, rawKernel]

private theorem coord_weighted_integrable {f : S3 → V} (hf : Integrable f σ) (i : Fin 4) :
    Integrable (fun q : S3 => coord i (q:E4) • f q) σ :=
  weight_smul_integrable hf ((coord_contDiff i).continuous.comp continuous_subtype_val)

private theorem rawAverage_integrable {f : S3 → V} (hf : Integrable f σ) (n : ℕ) (x : E4) :
    Integrable (fun q : S3 => rawKernel n x q • f q) σ :=
  weight_smul_integrable hf ((rawKernel_smooth_right n x).continuous.comp continuous_subtype_val)

private theorem rawAverage_succ (n : ℕ) {f : S3 → V} (hf : Integrable f σ) (x : E4) :
    rawAverage (n+1) f x = rawAverage n f x +
      ∑ i : Fin 4, coord i x • rawAverage n (fun q : S3 => coord i (q:E4) • f q) x := by
  let G := fun q : S3 => rawKernel n x q • f q
  let H := fun (i : Fin 4) (q : S3) => coord i x • (rawKernel n x q • (coord i (q:E4) • f q))
  have hG : Integrable G σ := rawAverage_integrable hf n x
  have hH (i : Fin 4) : Integrable (H i) σ :=
    Integrable.fun_smul (coord i x) (rawAverage_integrable (coord_weighted_integrable hf i) n x)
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
  unfold rawAverage
  simp_rw [he]
  rw [integral_add hG (integrable_finsetSum _ fun i _ => hH i), integral_finsetSum _ fun i _ => hH i]
  simp_rw [H, integral_smul]
  rfl

private theorem rawAverage_contDiff (n : ℕ) {f : S3 → V} (hf : Integrable f σ) :
    ContDiff ℝ ∞ (rawAverage n f) := by
  induction n generalizing f with
  | zero =>
    rw [rawAverage_zero]
    exact contDiff_const
  | succ n ih =>
    have hi (i : Fin 4) : ContDiff ℝ ∞ (fun x : E4 =>
        coord i x • rawAverage n (fun q : S3 => coord i (q:E4) • f q) x) :=
      (coord_contDiff i).smul (ih (coord_weighted_integrable hf i))
    have hsum : ContDiff ℝ ∞ (fun x : E4 =>
        ∑ i : Fin 4, coord i x • rawAverage n (fun q : S3 => coord i (q:E4) • f q) x) := by
      simpa only [Fin.sum_univ_four, add_assoc] using (((hi 0).add (hi 1)).add (hi 2)).add (hi 3)
    have eq : rawAverage (n+1) f = fun x : E4 => rawAverage n f x +
        ∑ i : Fin 4, coord i x • rawAverage n (fun q : S3 => coord i (q:E4) • f q) x :=
      funext (rawAverage_succ n hf)
    rw [eq]
    exact (ih hf).add hsum

private theorem average_realization (n : ℕ) (f : S3 → V) (p : S3) :
    average n f p = (mass n)⁻¹ • rawAverage n f p := by
  simp only [average, normalizedKernel, mul_smul, integral_smul, rawAverage]

private theorem average_intrinsically_smooth (n : ℕ) {f : S3 → V} (hf : Integrable f σ) :
    ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (average n f) := by
  have h : ContDiff ℝ ∞ (fun x : E4 => (mass n)⁻¹ • rawAverage n f x) :=
    (rawAverage_contDiff n hf).const_smul _
  have he : average n f = fun p : S3 => (mass n)⁻¹ • rawAverage n f p :=
    funext (average_realization n f)
  rw [he]
  exact h.contMDiff.comp (contMDiff_coe_sphere (E:=E4) (n:=3) (m:=∞))


private theorem kernel_mirror (n : ℕ) (p q : S3) (i : Fin 3) (t : ℝ) :
    rawKernel n (sphereCurveAmbient p i t) q =
      rawKernel n p (sphereCurveAmbient q i (-t)) := by
  unfold rawKernel
  apply congrArg (fun v : ℝ => (1+v)^n)
  simp only [sphereCurveAmbient, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, Real.cos_neg, Real.sin_neg, X_skew_on_native_ambient]
  ring

private theorem average_has_its_actual_weak_test_read (n : ℕ) {f : S3 → V} (hf : Integrable f σ)
    (p : S3) (i : Fin 3) :
    sphereXd i (average n f) p =
      (mass n)⁻¹ • (-(∫ q : S3, fderiv ℝ (rawKernel n p) (q:E4) (X i q) • f q ∂σ)) := by
  let R : ℝ × E4 → E4 := fun z => Real.cos (-z.1) • z.2 + Real.sin (-z.1) • X i z.2
  let H : ℝ × E4 → ℝ := (rawKernel n p) ∘ R
  let W (t : ℝ) (q : S3) := H (t, (q:E4))
  let D (t : ℝ) (q : S3) := fderiv ℝ H (t, (q:E4)) ((1:ℝ),(0:E4))
  have hR : ContDiff ℝ ∞ R :=
    ((Real.contDiff_cos.comp contDiff_fst.neg).smul contDiff_snd).add
      ((Real.contDiff_sin.comp contDiff_fst.neg).smul ((X i).contDiff.comp contDiff_snd))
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
  have hBound : ∀ᵐ q : S3 ∂σ, ∀ t ∈ Icc (-1:ℝ) 1, ‖D t q • f q‖ ≤ C * ‖f q‖ := by
    filter_upwards [] with q
    intro t ht
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC ⟨(t,q),⟨ht,mem_univ _⟩,rfl⟩) (norm_nonneg _)
  have hMeas (t : ℝ) : AEStronglyMeasurable (fun q => W t q • f q) σ :=
    (hW t).aestronglyMeasurable.smul hf.aestronglyMeasurable
  have hDMeas : AEStronglyMeasurable (fun q : S3 => D 0 q • f q) σ :=
    (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.smul hf.aestronglyMeasurable
  have hUnder := hasDerivAt_integral_of_dominated_loc_of_deriv_le hS
    (Filter.Eventually.of_forall hMeas) (weight_smul_integrable hf (hW 0)) hDMeas
    hBound (hf.norm.const_mul C)
    (Filter.Eventually.of_forall (fun q t _ => (hWt t q).smul_const (f q)))
  have hD0 (q : S3) :
      D 0 q = -(fderiv ℝ (rawKernel n p) (q:E4) (X i q)) := by
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (-t) • (q:E4)) (0:E4) 0 := by
      simpa only [Real.cos_neg, Real.sin_zero, neg_zero, zero_smul] using
        ((Real.hasDerivAt_cos (0:ℝ)).smul_const (q:E4))
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (-t) • X i q) (-(X i q)) 0 := by
      have he : (fun t : ℝ => Real.sin (-t) • X i q) = -(fun t : ℝ => Real.sin t • X i q) := by
        funext t
        change Real.sin (-t) • X i q = -(Real.sin t • X i q)
        rw [Real.sin_neg, neg_smul]
      rw [he]
      simpa only [Real.cos_zero,one_smul] using (((Real.hasDerivAt_sin (0:ℝ)).smul_const (X i q)).neg)
    have hc : HasDerivAt (fun t : ℝ => sphereCurveAmbient q i (-t)) (-(X i q)) 0 := by
      change HasDerivAt ((fun t : ℝ => Real.cos (-t) • (q:E4)) +
        (fun t : ℝ => Real.sin (-t) • X i q)) (-(X i q)) 0
      simpa only [zero_add] using hcos.add hsin
    have hφ := ((rawKernel_smooth_right n (p:E4)).differentiable (by simp) (q:E4)).hasFDerivAt
    have ht := hφ.comp_hasDerivAt_of_eq 0 hc (by simp only [neg_zero, sphereCurveAmbient_zero])
    rw [map_neg] at ht
    exact (hWt 0 q).unique ht
  have he : (fun t : ℝ => average n f (sphereTangentCurve p i t)) =
      fun t : ℝ => (mass n)⁻¹ • ∫ q : S3, W t q • f q ∂σ := by
    funext t
    rw [average_realization]
    unfold rawAverage
    congr 1
    apply integral_congr_ae
    filter_upwards [] with q
    change rawKernel n (sphereCurveAmbient p i t) q • f q =
      rawKernel n p (sphereCurveAmbient q i (-t)) • f q
    rw [kernel_mirror]
  change deriv (fun t : ℝ => average n f (sphereTangentCurve p i t)) 0 = _
  rw [he]
  change deriv ((mass n)⁻¹ • fun t : ℝ => ∫ q : S3, W t q • f q ∂σ) 0 = _
  rw [(hUnder.2.const_smul ((mass n)⁻¹)).deriv]
  simp only [hD0, neg_smul, integral_neg]

private theorem average_weak_row_exact (n : ℕ) {b : Fin 3 → S3 → V}
    {D : Fin 3 → Fin 3 → S3 → V} (hb : ∀ j, Integrable (b j) σ)
    (hrow : HasNativeWeakRows b D) (p : S3) (i j : Fin 3) :
    sphereXd i (average n (b j)) p = average n (D i j) p := by
  rw [average_has_its_actual_weak_test_read n (hb j), average_realization]
  rw [← hrow i j (rawKernel n p) (rawKernel_smooth_right n p)]
  rfl

private theorem smooth_average_coclosed (n : ℕ) {b : Fin 3 → S3 → V}
    (hb : ∀ j, Integrable (b j) σ) (hc : IsNativeWeakCoclosed b) (p : S3) :
    ∑ i : Fin 3, sphereNabla (fun j => average n (b j)) p i i = 0 := by
  have hDiag (i : Fin 3) :
      sphereNabla (fun j => average n (b j)) p i i = sphereXd i (average n (b i)) p := by
    fin_cases i <;> simp [sphereNabla, epsAct]
  let I (i : Fin 3) := ∫ q : S3, fderiv ℝ (rawKernel n p) (q:E4) (X i q) • b i q ∂σ
  calc
    _ = ∑ i : Fin 3, (mass n)⁻¹ • (-I i) :=
      Finset.sum_congr rfl (fun i _ => (hDiag i).trans (average_has_its_actual_weak_test_read n (hb i) p i))
    _ = (mass n)⁻¹ • (-(∑ i : Fin 3, I i)) := by
      rw [← Finset.smul_sum, Finset.sum_neg_distrib]
    _ = 0 := by
      rw [show (∑ i : Fin 3, I i) = 0 from hc (rawKernel n p) (rawKernel_smooth_right n p),
        neg_zero, smul_zero]


private theorem normPower_integrable {f : S3 → V} (k : ℕ) (hk : k ≠ 0)
    (hf : MemLp f (k : ℝ≥0∞) σ) : Integrable (fun p => ‖f p‖^k) σ := by
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk
  have hi := (memLp_one_iff_integrable).1 (hf.norm_rpow hk0 (by simp))
  simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using hi

private theorem eLpNorm_power_eq_real_integral {f : S3 → V} (k : ℕ) (hk : k ≠ 0)
    (hf : MemLp f (k : ℝ≥0∞) σ) :
    eLpNorm f (k : ℝ≥0∞) σ ^ k = ENNReal.ofReal (∫ p : S3, ‖f p‖^k ∂σ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (normPower_integrable k hk hf)
    (Filter.Eventually.of_forall (fun _ => by positivity))]
  exact (lintegral_norm_power_eq_lp_power hf.aestronglyMeasurable k hk).symm

private theorem normWeight_integrable {g : S3 → ℝ} (hg : Integrable g σ) (n : ℕ) (p : S3) :
    Integrable (fun q => normalizedKernel n p q * g q) σ := by
  have hC : Continuous (fun q : S3 => normalizedKernel n p q) :=
    (normalizedKernel_continuous n).comp (continuous_const.prodMk continuous_id)
  simpa only [smul_eq_mul] using (weight_smul_integrable hg hC)

private theorem average_norm_sq_pointwise_le (n : ℕ) {f : S3 → V} (hf : MemLp f (2:ℝ≥0∞) σ) (p : S3) :
    ‖average n f p‖^2 ≤ ∫ q : S3, normalizedKernel n p q * ‖f q‖^2 ∂σ := by
  let w := fun q : S3 => normalizedKernel n p q
  let a : ℝ := ∫ q : S3, w q * ‖f q‖ ∂σ
  have h1 : Integrable (fun q : S3 => w q*‖f q‖) σ :=
    normWeight_integrable (hf.integrable (by norm_num)).norm n p
  have h2 : Integrable (fun q : S3 => w q*‖f q‖^2) σ :=
    normWeight_integrable (normPower_integrable 2 (by decide) hf) n p
  have hw : Integrable w σ := normalizedKernel_integrable_right n p
  have hWa : ∀ q : S3, 0 ≤ w q := normalizedKernel_nonneg n p
  have ha : 0 ≤ a := integral_nonneg (fun q => mul_nonneg (hWa q) (norm_nonneg _))
  have hA : ‖average n f p‖ ≤ a := by
    calc
      _ ≤ ∫ q : S3, ‖w q • f q‖ ∂σ := norm_integral_le_integral_norm _
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with q
        rw [norm_smul, Real.norm_of_nonneg (hWa q)]
  have hsq : ‖average n f p‖ ^ 2 ≤ a^2 := (sq_le_sq₀ (norm_nonneg _) ha).2 hA
  have hv : 0 ≤ ∫ q : S3, w q * (‖f q‖-a)^2 ∂σ :=
    integral_nonneg (fun q => mul_nonneg (hWa q) (sq_nonneg _))
  have he : (fun q : S3 => w q * (‖f q‖-a)^2) =
      fun q : S3 => (w q*‖f q‖^2-(2*a)*(w q*‖f q‖))+a^2*w q := by
    funext q
    ring
  let F1 : S3 → ℝ := fun q => w q*‖f q‖^2
  let F2 : S3 → ℝ := fun q => 2*a*(w q*‖f q‖)
  let F3 : S3 → ℝ := fun q => a^2*w q
  have hi1 : Integrable F1 σ := h2
  have hi2 : Integrable F2 σ := h1.const_mul (2*a)
  have hi3 : Integrable F3 σ := hw.const_mul (a^2)
  rw [he] at hv
  change 0 ≤ ∫ q : S3, (F1-F2) q+F3 q ∂σ at hv
  have hs : (∫ q : S3, (F1-F2) q ∂σ) = (∫ q : S3, F1 q ∂σ) - ∫ q : S3, F2 q ∂σ :=
    integral_sub hi1 hi2
  rw [integral_add (hi1.sub hi2) hi3, hs] at hv
  dsimp only [F1,F2,F3] at hv
  rw [integral_const_mul, integral_const_mul] at hv
  change 0 ≤ (∫ q : S3, w q*‖f q‖^2 ∂σ) - 2*a*a + a^2*(∫ q : S3, w q ∂σ) at hv
  rw [show (∫ q : S3, w q ∂σ) = 1 from normalizedKernel_row_mass n p] at hv
  change ‖average n f p‖^2 ≤ ∫ q : S3, w q*‖f q‖^2 ∂σ
  nlinarith only [hv, hsq]

private theorem weighted_product_integrable (n : ℕ) {g : S3 → ℝ} (hg : Integrable g σ) :
    Integrable (fun pq : S3 × S3 => normalizedKernel n pq.1 pq.2 * g pq.2) (σ.prod σ) := by
  let u : S3 × S3 → ℝ := fun pq => normalizedKernel n pq.1 pq.2
  have hu : Continuous u := normalizedKernel_continuous n
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hu.norm.continuousOn
  have hm : AEStronglyMeasurable (fun pq : S3 × S3 => g pq.2) (σ.prod σ) :=
    hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hm0 : AEStronglyMeasurable (fun pq : S3 × S3 => C*‖g pq.2‖) (σ.prod σ) :=
    (aestronglyMeasurable_const.mul hm.norm)
  have hi : Integrable (fun pq : S3 × S3 => C*‖g pq.2‖) (σ.prod σ) := by
    apply (integrable_prod_iff hm0).2
    refine ⟨Filter.Eventually.of_forall (fun _ => hg.norm.const_mul C), ?_⟩
    change Integrable (fun _ : S3 => ∫ q : S3, ‖C*‖g q‖‖ ∂σ) σ
    exact integrable_const _
  refine hi.mono' (hu.aestronglyMeasurable.mul hm) ?_
  filter_upwards [] with pq
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC ⟨pq, mem_univ _,rfl⟩) (norm_nonneg _)

private theorem average_L2Contractive (n : ℕ) {f : S3 → V} (hf : MemLp f (2:ℝ≥0∞) σ) :
    MemLp (average n f) 2 σ ∧ eLpNorm (average n f) 2 σ ≤ eLpNorm f 2 σ := by
  have hC : Continuous (average n f) := (average_intrinsically_smooth n (hf.integrable (by norm_num))).continuous
  have ha : MemLp (average n f) (2:ℝ≥0∞) σ := by
    let _ : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
    exact ContinuousMap.memLp σ ℝ (⟨average n f,hC⟩ : C(S3,V))
  refine ⟨ha, ?_⟩
  let G (p q : S3) := normalizedKernel n p q * ‖f q‖^2
  have hSq := normPower_integrable 2 (by decide) hf
  have hG : Integrable (Function.uncurry G) (σ.prod σ) := weighted_product_integrable n hSq
  have hM := integral_mono (normPower_integrable 2 (by decide) ha) hG.integral_prod_left
    (average_norm_sq_pointwise_le n hf)
  have hBound : (∫ p : S3, ‖average n f p‖^2 ∂σ) ≤ ∫ q : S3, ‖f q‖^2 ∂σ := by
    calc
      _ ≤ ∫ p : S3, ∫ q : S3, G p q ∂σ ∂σ := hM
      _ = ∫ q : S3, ∫ p : S3, G p q ∂σ ∂σ := integral_integral_swap hG
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with q
        simp_rw [G]
        rw [integral_mul_const, normalizedKernel_column_mass, one_mul]
  have hcast : ((2:ℕ):ℝ≥0∞) = (2:ℝ≥0∞) := by norm_num
  have hAeq := eLpNorm_power_eq_real_integral 2 (by decide)
    (show MemLp (average n f) ((2:ℕ):ℝ≥0∞) σ by rwa [hcast])
  have hFeq := eLpNorm_power_eq_real_integral 2 (by decide)
    (show MemLp f ((2:ℕ):ℝ≥0∞) σ by rwa [hcast])
  rw [hcast] at hAeq hFeq
  have hp : eLpNorm (average n f) 2 σ ^ 2 ≤ eLpNorm f 2 σ ^ 2 := by
    rw [hAeq, hFeq]
    exact ENNReal.ofReal_le_ofReal hBound
  have hp' := ENNReal.toReal_mono (ENNReal.pow_ne_top hf.eLpNorm_ne_top) hp
  rw [ENNReal.toReal_pow, ENNReal.toReal_pow] at hp'
  have hreal := (sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).1 hp'
  exact (ENNReal.toReal_le_toReal ha.eLpNorm_ne_top hf.eLpNorm_ne_top).1 hreal


private theorem ratio_tendsto_zero (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) :
    Tendsto (fun n : ℕ =>
      (σ.real univ / σ.real (Metric.ball fixedPoint (δ/2))) *
        ((2-δ^2/2)/(2-(δ/2)^2/2))^n) atTop (𝓝 0) := by
  have hs : δ^2 ≤ (1:ℝ)^2 := (sq_le_sq₀ hδ.le (by norm_num)).2 hδ'.le
  have hd : 0 < 2-(δ/2)^2/2 := by nlinarith
  have h0 : 0 ≤ (2-δ^2/2)/(2-(δ/2)^2/2) := div_nonneg (by nlinarith) hd.le
  have h1 : (2-δ^2/2)/(2-(δ/2)^2/2) < 1 := (div_lt_one hd).2 (by nlinarith [sq_pos_of_pos hδ])
  simpa only [mul_zero] using (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1) :
    Tendsto (fun n : ℕ => (σ.real univ / σ.real (Metric.ball fixedPoint (δ/2))) *
      ((2-δ^2/2)/(2-(δ/2)^2/2))^n) atTop (𝓝 ((σ.real univ / σ.real (Metric.ball fixedPoint (δ/2)))*0)))

private theorem average_sub (n : ℕ) {f g : S3 → V} (hf : Integrable f σ) (hg : Integrable g σ) :
    average n (fun p => f p - g p) = fun p => average n f p - average n g p := by
  funext p
  have hw : Continuous (fun q : S3 => normalizedKernel n p q) :=
    (normalizedKernel_continuous n).comp (continuous_const.prodMk continuous_id)
  unfold average
  simp_rw [smul_sub]
  rw [integral_sub (weight_smul_integrable hf hw) (weight_smul_integrable hg hw)]

private theorem average_uniformly_tendsto {g : S3 → V} (hg : Continuous g) :
    TendstoUniformly (fun n : ℕ => average n g) g atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hi : Integrable g σ := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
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
  have hDiff : Integrable (fun q : S3 => g q - g p) σ := hi.sub (integrable_const _)
  have hIn := weight_smul_integrable hDiff hw
  have hA : average n g p - g p = ∫ q : S3, w q • (g q - g p) ∂σ := by
    simp_rw [smul_sub]
    rw [integral_sub (weight_smul_integrable hi hw) (weight_smul_integrable (integrable_const _) hw)]
    rw [integral_smul_const, show (∫ q : S3, w q ∂σ)=1 from normalizedKernel_row_mass n p, one_smul]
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
  have hTail : (∫ q in U, w q ∂σ) < (ε/2)/(2*M+1) :=
    (normalizedKernel_tail_bound n hδ hδ' p).trans_lt hn
  have hTail0 : 0 ≤ ∫ q in U, w q ∂σ := integral_nonneg (normalizedKernel_nonneg n p)
  rw [dist_comm, dist_eq_norm, hA]
  calc
    _ ≤ ∫ q : S3, ‖w q • (g q-g p)‖ ∂σ := norm_integral_le_integral_norm _
    _ ≤ ∫ q : S3, (ε/2)*w q + (2*M)*(U.indicator w) q ∂σ :=
      integral_mono hIn.norm hint hbound
    _ = (ε/2)+(2*M)*(∫ q in U, w q ∂σ) := by
      rw [integral_add (hwi.const_mul _) ((hwi.indicator hUm).const_mul _),
        integral_const_mul, integral_const_mul, integral_indicator hUm,
        show (∫ q : S3, w q ∂σ)=1 from normalizedKernel_row_mass n p, mul_one]
    _ < ε := by
      have hh := (lt_div_iff₀ (show 0 < 2*M+1 by positivity)).1 hTail
      nlinarith only [hh,hTail0]

private theorem Lp_dist_eq_toReal {g f : S3 → V} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hg : MemLp g r σ) (hf : MemLp f r σ) :
    dist (hg.toLp g) (hf.toLp f) = (eLpNorm (fun p => g p-f p) r σ).toReal := by
  rw [Lp.dist_def]
  congr 1
  exact eLpNorm_congr_ae (hg.coeFn_toLp.sub hf.coeFn_toLp)

private theorem average_strong_L2_of_continuous {g : S3 → V} (hg : Continuous g) :
    StrongNativeLp 2 (fun n => average n g) g := by
  let S : ℝ≥0∞ := σ univ ^ (1/(2:ℝ))
  have hS : S ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top σ univ)).ne
  let _ : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  have hMem : MemLp g (2:ℝ≥0∞) σ := ContinuousMap.memLp σ ℝ (⟨g,hg⟩ : C(S3,V))
  have hA (n : ℕ) := (average_L2Contractive n hMem).1
  refine ENNReal.tendsto_nhds_zero.2 (fun ε hε => ?_)
  by_cases hεt : ε = ⊤
  · rw [hεt]
    exact Filter.Eventually.of_forall (fun _ => le_top)
  · have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    let δ := ε.toReal / (S.toReal+1)
    have hδ : 0 < δ := div_pos hεr (by positivity)
    filter_upwards [Metric.tendstoUniformly_iff.mp (average_uniformly_tendsto hg) δ hδ] with n hn
    have hd p : ‖average n g p-g p‖ ≤ δ := by
      have hh := hn p
      rw [dist_comm, dist_eq_norm] at hh
      exact hh.le
    have hEst : eLpNorm (fun p => average n g p-g p) (2:ℝ≥0∞) σ ≤ S*ENNReal.ofReal δ := by
      change eLpNorm (average n g - g) (2:ℝ≥0∞) σ ≤ _
      simpa only [S, ENNReal.toReal_ofNat, one_div] using
        eLpNorm_le_of_ae_bound (μ:=σ) (p:=2) ((hA n).sub hMem).aestronglyMeasurable
          (Filter.Eventually.of_forall hd)
    refine hEst.trans ((ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hS ENNReal.ofReal_ne_top) hεt).1 ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le]
    have he : (S.toReal+1)*δ = ε.toReal := by
      dsimp [δ]
      field_simp [show S.toReal+1 ≠ 0 by positivity]
    nlinarith [hδ.le]

private theorem average_strong_L2 {f : S3 → V} (hf : MemLp f (2:ℝ≥0∞) σ) :
    StrongNativeLp 2 (fun n => average n f) f := by
  let _ : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  have hA (n : ℕ) := (average_L2Contractive n hf).1
  refine ENNReal.tendsto_nhds_zero.2 (fun ε hε => ?_)
  by_cases hεt : ε = ⊤
  · rw [hεt]
    exact Filter.Eventually.of_forall (fun _ => le_top)
  · have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    let δ := ε.toReal/4
    have hδ : 0 < δ := by positivity
    have hd := ContinuousMap.toLp_denseRange V σ (p:=(2:ℝ≥0∞)) ℝ (by simp)
    obtain ⟨g,hg⟩ := Metric.denseRange_iff.mp hd (hf.toLp f) δ hδ
    have hgM : MemLp (fun p => g p) (2:ℝ≥0∞) σ := ContinuousMap.memLp σ ℝ g
    have hcLp : (ContinuousMap.toLp (2:ℝ≥0∞) σ ℝ) g = hgM.toLp (⇑g) := by
      apply Lp.ext
      have hgc : ⇑((ContinuousMap.toLp (2:ℝ≥0∞) σ ℝ) g) =ᵐ[σ] ⇑g := by
        apply ContinuousMap.coeFn_toLp
      exact hgc.trans hgM.coeFn_toLp.symm
    have hDist : dist (hgM.toLp g) (hf.toLp f) < δ := by
      rw [hcLp] at hg
      have he : (fun p : S3 => g p-f p) = -(fun p : S3 => f p-g p) := by
        funext p
        change g p-f p = -(f p-g p)
        abel
      calc
        _ = (eLpNorm (fun p : S3 => g p-f p) (2:ℝ≥0∞) σ).toReal := Lp_dist_eq_toReal hgM hf
        _ = (eLpNorm (fun p : S3 => f p-g p) (2:ℝ≥0∞) σ).toReal := by rw [he,eLpNorm_neg]
        _ = _ := (Lp_dist_eq_toReal hf hgM).symm
        _ < δ := hg
    have hLt : eLpNorm (fun p => g p-f p) (2:ℝ≥0∞) σ < ENNReal.ofReal δ := by
      apply (ENNReal.toReal_lt_toReal (hgM.sub hf).eLpNorm_ne_top ENNReal.ofReal_ne_top).1
      rw [ENNReal.toReal_ofReal hδ.le]
      calc
        (eLpNorm (fun p => g p-f p) (2:ℝ≥0∞) σ).toReal =
          dist (hgM.toLp g) (hf.toLp f) := (Lp_dist_eq_toReal hgM hf).symm
        _ < δ := hDist
    have hLt' : eLpNorm (fun p => f p-g p) (2:ℝ≥0∞) σ < ENNReal.ofReal δ := by
      have hh : (fun p => f p-g p) = -(fun p => g p-f p) := by
        funext p
        change f p-g p = -(g p-f p)
        abel
      rw [hh, eLpNorm_neg]
      exact hLt
    filter_upwards [ENNReal.tendsto_nhds_zero.1 (average_strong_L2_of_continuous g.continuous)
      (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)] with n hn
    let a := fun p => average n f p-average n g p
    let b := fun p => average n g p-g p
    let c := fun p => g p-f p
    have ha1 : MemLp a (2:ℝ≥0∞) σ := (hA n).sub (average_L2Contractive n hgM).1
    have hb1 : MemLp b (2:ℝ≥0∞) σ := (average_L2Contractive n hgM).1.sub hgM
    have hc1 : MemLp c (2:ℝ≥0∞) σ := hgM.sub hf
    have ha : eLpNorm a (2:ℝ≥0∞) σ < ENNReal.ofReal δ := by
      rw [show a = average n (fun p => f p-g p) from (average_sub n (hf.integrable (by norm_num))
        (hgM.integrable (by norm_num))).symm]
      exact (average_L2Contractive n (hf.sub hgM)).2.trans_lt hLt'
    have hTri : eLpNorm (fun p => average n f p-f p) (2:ℝ≥0∞) σ ≤
        eLpNorm a 2 σ + eLpNorm b 2 σ + eLpNorm c 2 σ := by
      rw [show (fun p => average n f p-f p) = (a+b)+c from funext (fun p => by
        change _ = (average n f p-average n g p)+(average n g p-g p)+(g p-f p)
        abel)]
      have e1 : eLpNorm ((a+b)+c) (2:ℝ≥0∞) σ ≤ eLpNorm (a+b) 2 σ + eLpNorm c 2 σ :=
        eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)
      have e2 : eLpNorm (a+b) (2:ℝ≥0∞) σ ≤ eLpNorm a 2 σ + eLpNorm b 2 σ :=
        eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)
      exact e1.trans (add_le_add_left e2 (eLpNorm c (2:ℝ≥0∞) σ))
    let z : ℝ≥0∞ := ENNReal.ofReal δ
    have hnn : eLpNorm b (2:ℝ≥0∞) σ ≤ z := hn
    have hcc : eLpNorm c (2:ℝ≥0∞) σ ≤ z := hLt.le
    have hTwo : eLpNorm a (2:ℝ≥0∞) σ + eLpNorm b (2:ℝ≥0∞) σ ≤ z+z :=
      add_le_add ha.le hnn
    have hThree : eLpNorm a (2:ℝ≥0∞) σ + eLpNorm b (2:ℝ≥0∞) σ + eLpNorm c (2:ℝ≥0∞) σ
        ≤ z+z+z := add_le_add hTwo hcc
    have hnum : z+z+z ≤ ε := by
      change ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ ≤ ε
      rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (add_nonneg hδ.le hδ.le) hδ.le]
      have hδδ : δ+δ+δ ≤ ε.toReal := by dsimp [δ]; linarith
      exact (ENNReal.ofReal_le_ofReal hδδ).trans_eq (ENNReal.ofReal_toReal hεt)
    exact hTri.trans (hThree.trans hnum)


private theorem average_eps (n : ℕ) (b : Fin 3 → S3 → V) (p : S3) (i j : Fin 3) :
    average n (fun q => epsAct (fun k => b k q) i j) p =
      epsAct (fun k => average n (b k) p) i j := by
  fin_cases i <;> fin_cases j <;> simp [epsAct, average, smul_neg, integral_neg]

private theorem eps_memLp {b : Fin 3 → S3 → V} (hb : ∀ j, MemLp (b j) (2:ℝ≥0∞) σ)
    (i j : Fin 3) : MemLp (fun q => epsAct (fun k => b k q) i j) 2 σ := by
  fin_cases i <;> fin_cases j <;>
    first
    | simpa [epsAct] using (memLp_const (0:V) : MemLp (fun _ : S3 => (0:V)) 2 σ)
    | exact hb 0
    | exact hb 1
    | exact hb 2
    | exact (hb 0).neg
    | exact (hb 1).neg
    | exact (hb 2).neg

private theorem weakNabla_memLp {b : Fin 3 → S3 → V} {D : Fin 3 → Fin 3 → S3 → V}
    (hb : ∀ j, MemLp (b j) (2:ℝ≥0∞) σ) (hD : ∀ i j, MemLp (D i j) (2:ℝ≥0∞) σ)
    (i j : Fin 3) : MemLp (fun q => weakRoundNabla b D q i j) 2 σ :=
  (hD i j).sub (eps_memLp hb i j)

private theorem smooth_average_nabla_exact (n : ℕ) {b : Fin 3 → S3 → V} {D : Fin 3 → Fin 3 → S3 → V}
    (hb : ∀ j, MemLp (b j) (2:ℝ≥0∞) σ) (hD : ∀ i j, MemLp (D i j) (2:ℝ≥0∞) σ)
    (hrow : HasNativeWeakRows b D) (p : S3) (i j : Fin 3) :
    sphereNabla (fun j => average n (b j)) p i j =
      average n (fun q => weakRoundNabla b D q i j) p := by
  rw [sphereNabla, average_weak_row_exact n (fun j => (hb j).integrable (by norm_num)) hrow]
  change average n (D i j) p - epsAct (fun k => average n (b k) p) i j =
    average n (fun q => D i j q-epsAct (fun k => b k q) i j) p
  rw [average_sub n ((hD i j).integrable (by norm_num)) ((eps_memLp hb i j).integrable (by norm_num))]
  change _ = average n (D i j) p - average n (fun q => epsAct (fun k => b k q) i j) p
  rw [average_eps]

private theorem smooth_average_nabla_strong {b : Fin 3 → S3 → V} {D : Fin 3 → Fin 3 → S3 → V}
    (hb : ∀ j, MemLp (b j) (2:ℝ≥0∞) σ) (hD : ∀ i j, MemLp (D i j) (2:ℝ≥0∞) σ)
    (hrow : HasNativeWeakRows b D) (i j : Fin 3) :
    StrongNativeLp 2 (fun n p => sphereNabla (fun j => average n (b j)) p i j)
      (fun p => weakRoundNabla b D p i j) := by
  simp_rw [smooth_average_nabla_exact _ hb hD hrow]
  exact average_strong_L2 (weakNabla_memLp hb hD i j)

private theorem StrongNativeLp.toLp_tendsto {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {f : ℕ → S3 → V} {g : S3 → V} (hf : ∀ n, MemLp (f n) r σ) (hg : MemLp g r σ)
    (h : StrongNativeLp r f g) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  apply tendsto_iff_dist_tendsto_zero.2
  simp_rw [Lp_dist_eq_toReal]
  have hC := (ENNReal.continuousAt_toReal (show (0:ℝ≥0∞) ≠ ⊤ by simp)).tendsto.comp h
  change Tendsto (fun n => (eLpNorm (fun p => f n p-g p) r σ).toReal) atTop
    (𝓝 ((0:ℝ≥0∞).toReal)) at hC
  rwa [ENNReal.toReal_zero] at hC

private theorem integral_norm_power_eq_toReal {f : S3 → V} (k : ℕ) (hk : k ≠ 0)
    (hf : MemLp f (k : ℝ≥0∞) σ) :
    (∫ p : S3, ‖f p‖^k ∂σ) = (eLpNorm f (k:ℝ≥0∞) σ).toReal^k := by
  have h0 : 0 ≤ ∫ p : S3, ‖f p‖^k ∂σ := integral_nonneg (fun _ => by positivity)
  rw [← ENNReal.toReal_pow, eLpNorm_power_eq_real_integral k hk hf, ENNReal.toReal_ofReal h0]



open private sphere_value_has_its_actual_smooth_ambient_extension from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity
open private rawDirectionalEnergyDensity from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate

private theorem squared_integral_memLp {f : S3 → V} (hf : MemLp f (2:ℝ≥0∞) σ) :
    (∫ p : S3, ‖f p‖^2 ∂σ) = (eLpNorm f 2 σ).toReal^2 := by
  have he : ((2:ℕ):ℝ≥0∞) = (2:ℝ≥0∞) := by norm_num
  have hm : MemLp f ((2:ℕ):ℝ≥0∞) σ := by rwa [he]
  have h := integral_norm_power_eq_toReal 2 (by decide) hm
  rwa [he] at h

private theorem fourth_integral_memLp {f : S3 → V} (hf : MemLp f (4:ℝ≥0∞) σ) :
    (∫ p : S3, ‖f p‖^4 ∂σ) = (eLpNorm f 4 σ).toReal^4 := by
  have he : ((4:ℕ):ℝ≥0∞) = (4:ℝ≥0∞) := by norm_num
  have hm : MemLp f ((4:ℕ):ℝ≥0∞) σ := by rwa [he]
  have h := integral_norm_power_eq_toReal 4 (by decide) hm
  rwa [he] at h


private theorem sphereXd_smooth_sub {f g : S3 → V}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ g)
    (i : Fin 3) (p : S3) :
    sphereXd i (fun q => f q-g q) p = sphereXd i f p-sphereXd i g p := by
  obtain ⟨F,hF,ef⟩ := sphere_value_has_its_actual_smooth_ambient_extension hf
  obtain ⟨G,hG,eg⟩ := sphere_value_has_its_actual_smooth_ambient_extension hg
  have hh : ∀ q : S3, (F-G) q = f q-g q := fun q => by simp [ef q,eg q]
  rw [← the_same_read_of_any_ambient_extension_is_the_intrinsic_tangent_jet i p
    ((hF.sub hG).differentiable (by simp) p) hh,
    ← the_same_read_of_any_ambient_extension_is_the_intrinsic_tangent_jet i p
      (hF.differentiable (by simp) p) ef,
    ← the_same_read_of_any_ambient_extension_is_the_intrinsic_tangent_jet i p
      (hG.differentiable (by simp) p) eg]
  change fderiv ℝ (F-G) (p:E4) (X i p) = fderiv ℝ F (p:E4) (X i p) - fderiv ℝ G (p:E4) (X i p)
  rw [fderiv_sub (hF.differentiable (by simp) p) (hG.differentiable (by simp) p)]
  rfl

local instance native_Lp4_exp : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩

private theorem average_L4_cauchy {b : Fin 3 → S3 → V} {D : Fin 3 → Fin 3 → S3 → V}
    (hb : ∀ j, MemLp (b j) (2:ℝ≥0∞) σ) (hD : ∀ i j, MemLp (D i j) (2:ℝ≥0∞) σ)
    (hr : HasNativeWeakRows b D) (j : Fin 3) :
    ∃ (ha : ∀ n, MemLp (average n (b j)) (4:ℝ≥0∞) σ),
      CauchySeq (fun n => (ha n).toLp (average n (b j))) := by
  let _ : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
  let a (n : ℕ) := average n (b j)
  let v (i : Fin 3) (n : ℕ) := average n (D i j)
  have hInt (j : Fin 3) : Integrable (b j) σ := (hb j).integrable (by norm_num)
  have hs (n : ℕ) : ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (a n) := average_intrinsically_smooth n (hInt j)
  have ha (n : ℕ) : MemLp (a n) (4:ℝ≥0∞) σ :=
    ContinuousMap.memLp σ ℝ (⟨a n,(hs n).continuous⟩ : C(S3,V))
  have ha2 (n : ℕ) : MemLp (a n) (2:ℝ≥0∞) σ := (average_L2Contractive n (hb j)).1
  have hv2 (i : Fin 3) (n : ℕ) : MemLp (v i n) (2:ℝ≥0∞) σ := (average_L2Contractive n (hD i j)).1
  refine ⟨ha, ?_⟩
  let a4 (n : ℕ) : Lp V 4 σ := (ha n).toLp (a n)
  let a2 (n : ℕ) : Lp V 2 σ := (ha2 n).toLp (a n)
  let v2 (i : Fin 3) (n : ℕ) : Lp V 2 σ := (hv2 i n).toLp (v i n)
  have hTa := (average_strong_L2 (hb j)).toLp_tendsto ha2 (hb j)
  have hTv (i : Fin 3) := (average_strong_L2 (hD i j)).toLp_tendsto (hv2 i) (hD i j)
  have hDista := cauchySeq_iff_tendsto_dist_atTop_0.mp hTa.cauchySeq
  have hDistv (i : Fin 3) := cauchySeq_iff_tendsto_dist_atTop_0.mp (hTv i).cauchySeq
  let H (k : ℕ × ℕ) := dist (a2 k.1) (a2 k.2)^2 + ∑ i : Fin 3, dist (v2 i k.1) (v2 i k.2)^2
  have ht : Tendsto H atTop (𝓝 0) := by
    have ho := ((hDistv 0).pow 2).add ((hDistv 1).pow 2)
    have hsum := ho.add ((hDistv 2).pow 2)
    have htotal := (hDista.pow 2).add hsum
    change Tendsto (fun k : ℕ×ℕ => dist (a2 k.1) (a2 k.2)^2 +
      (dist (v2 0 k.1) (v2 0 k.2)^2+dist (v2 1 k.1) (v2 1 k.2)^2+dist (v2 2 k.1) (v2 2 k.2)^2))
      atTop (𝓝 (0^2+((0:ℝ)^2+0^2+0^2))) at htotal
    simpa only [H, Fin.sum_univ_three, add_assoc, zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] using htotal
  obtain ⟨C,hC,hS⟩ := the_same_native_smooth_scalar_coefficient_has_its_actual_L4_bound
  have hBound (n m : ℕ) : dist (a4 n) (a4 m)^4 ≤ C * H (n,m)^2 := by
    have hN := hS (fun p => a n p-a m p) ((hs n).sub (hs m))
    have hK (i : Fin 3) (p : S3) : sphereXd i (fun q => a n q-a m q) p = v i n p - v i m p := by
      rw [sphereXd_smooth_sub (hs n) (hs m)]
      exact congrArg₂ (fun u v : V => u-v) (average_weak_row_exact n hInt hr p i j) (average_weak_row_exact m hInt hr p i j)
    have hID : (∫ p : S3, rawDirectionalEnergyDensity (fun q => a n q-a m q) p ∂σ) = H (n,m) := by
      unfold H
      simp_rw [rawDirectionalEnergyDensity, hK]
      let F : S3 → ℝ := fun q => ‖(a n - a m) q‖^2
      let G (i : Fin 3) (q : S3) : ℝ := ‖(v i n-v i m) q‖^2
      have hi : Integrable F σ := normPower_integrable 2 (by decide) ((ha2 n).sub (ha2 m))
      have hj (i : Fin 3) : Integrable (G i) σ := normPower_integrable 2 (by decide) ((hv2 i n).sub (hv2 i m))
      change (∫ q : S3, F q + ∑ i : Fin 3, G i q ∂σ) = _
      have hSum : (∫ q : S3, ∑ i : Fin 3, G i q ∂σ) = ∑ i : Fin 3, ∫ q : S3, G i q ∂σ :=
        integral_finsetSum Finset.univ (fun i _ => hj i)
      rw [integral_add hi (integrable_finsetSum Finset.univ (fun i _ => hj i)), hSum]
      have eF : (∫ q : S3, F q ∂σ) = dist (a2 n) (a2 m)^2 := by
        exact (squared_integral_memLp ((ha2 n).sub (ha2 m))).trans
          (congrArg (fun t : ℝ => t^2) (Lp_dist_eq_toReal (ha2 n) (ha2 m)).symm)
      have eG (i : Fin 3) : (∫ q : S3, G i q ∂σ) = dist (v2 i n) (v2 i m)^2 := by
        exact (squared_integral_memLp ((hv2 i n).sub (hv2 i m))).trans
          (congrArg (fun t : ℝ => t^2) (Lp_dist_eq_toReal (hv2 i n) (hv2 i m)).symm)
      simp_rw [eF,eG]
    rw [hID] at hN
    change (∫ q : S3, ‖(a n-a m) q‖^4 ∂σ) ≤ _ at hN
    calc
      _ = (eLpNorm (a n-a m) (4:ℝ≥0∞) σ).toReal^4 :=
        congrArg (fun t : ℝ => t^4) (Lp_dist_eq_toReal (ha n) (ha m))
      _ = _ := (fourth_integral_memLp ((ha n).sub (ha m))).symm
      _ ≤ _ := hN
  have htC : Tendsto (fun k => C*H k^2) atTop (𝓝 (0:ℝ)) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] using (ht.pow 2).const_mul C
  apply Metric.cauchySeq_iff.2
  intro ε hε
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.1 (htC.eventually (gt_mem_nhds (pow_pos hε 4)))
  refine ⟨max k.1 k.2, fun n hn m hm => ?_⟩
  have hle : k ≤ (n,m) := ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hm⟩
  apply lt_of_not_ge
  intro hget
  exact (not_lt_of_ge (pow_le_pow_left₀ hε.le hget 4)) ((hBound n m).trans_lt (hk (n,m) hle))


private theorem lp_memLp_self_toLp {r : ℝ≥0∞} (x : Lp V r σ) : (Lp.memLp x).toLp (⇑x) = x := by
  apply Lp.ext
  exact (Lp.memLp x).coeFn_toLp

private theorem StrongNativeLp.of_toLp_tendsto {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {f : ℕ → S3 → V} {g : S3 → V} (hf : ∀ n, MemLp (f n) r σ) (hg : MemLp g r σ)
    (h : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g))) :
    StrongNativeLp r f g := by
  have ht := (tendsto_iff_dist_tendsto_zero.1 h)
  simp_rw [Lp_dist_eq_toReal] at ht
  unfold StrongNativeLp
  have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  have hEq : (fun n => ENNReal.ofReal ((eLpNorm (fun p => f n p-g p) r σ).toReal)) =
      (fun n => eLpNorm (fun p => f n p-g p) r σ) := by
    funext n
    exact ENNReal.ofReal_toReal ((hf n).sub hg).eLpNorm_ne_top
  rw [← hEq]
  change Tendsto (fun n => ENNReal.ofReal ((eLpNorm (fun p => f n p-g p) r σ).toReal)) atTop
    (𝓝 (ENNReal.ofReal 0)) at hh
  rwa [ENNReal.ofReal_zero] at hh

private theorem StrongNativeLp.lower {p q : ℝ≥0∞} (hp : 0 < p) (hq : q ≠ ⊤) (hpq : p ≤ q)
    {f : ℕ → S3 → V} {g : S3 → V} (hf : ∀ n, MemLp (f n) q σ) (hg : MemLp g q σ)
    (h : StrongNativeLp q f g) :
    StrongNativeLp p f g := by
  let c := σ univ ^ (1/p.toReal - 1/q.toReal)
  have hc : c ≠ ⊤ := by
    apply (ENNReal.rpow_lt_top_of_nonneg ?_ (measure_ne_top σ _)).ne
    rw [sub_nonneg, one_div, one_div]
    exact inv_anti₀ (ENNReal.toReal_pos hp.ne' (ne_top_of_le_ne_top hq hpq)) (ENNReal.toReal_mono hq hpq)
  have hLim : Tendsto (fun n => eLpNorm (fun x => f n x - g x) q σ*c) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul h (Or.inr hc) tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ => bot_le)
    (fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq ((hf n).sub hg).aestronglyMeasurable)

private theorem average_strong_L4_of_weak_rows {b : Fin 3 → S3 → V} {D : Fin 3 → Fin 3 → S3 → V}
    (hb : ∀ j, MemLp (b j) (2:ℝ≥0∞) σ) (hD : ∀ i j, MemLp (D i j) (2:ℝ≥0∞) σ)
    (hrow : HasNativeWeakRows b D) (j : Fin 3) :
    MemLp (b j) 4 σ ∧ StrongNativeLp 4 (fun n => average n (b j)) (b j) := by
  let _ : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨h4,hC⟩ := average_L4_cauchy hb hD hrow j
  have hLim : ∃ g : Lp V 4 σ, Tendsto (fun n => (h4 n).toLp (average n (b j))) atTop (𝓝 g) :=
    cauchySeq_tendsto_of_complete hC
  obtain ⟨g,hg⟩ := hLim
  let gVal : S3 → V := ⇑g
  have g4 : MemLp gVal 4 σ := Lp.memLp g
  have g2 : MemLp gVal 2 σ := g4.mono_exponent (by norm_num)
  have hStrong4 : StrongNativeLp 4 (fun n => average n (b j)) gVal := by
    apply StrongNativeLp.of_toLp_tendsto h4 g4
    simpa only [gVal, lp_memLp_self_toLp] using hg
  have hStrong2 := hStrong4.lower (p:=2) (q:=4) (by norm_num) (by simp) (by norm_num) h4 g4
  have h2 (n : ℕ) : MemLp (average n (b j)) 2 σ := (average_L2Contractive n (hb j)).1
  have he := tendsto_nhds_unique (hStrong2.toLp_tendsto h2 g2)
    ((average_strong_L2 (hb j)).toLp_tendsto h2 (hb j))
  have hgAE : gVal =ᵐ[σ] b j :=
    g2.coeFn_toLp.symm.trans (by rw [he]; exact (hb j).coeFn_toLp)
  refine ⟨(memLp_congr_ae hgAE).1 g4, ?_⟩
  have hEq : (fun n => eLpNorm (fun p => average n (b j) p-gVal p) 4 σ) =
      fun n => eLpNorm (fun p => average n (b j) p-b j p) 4 σ := by
    funext n
    exact eLpNorm_congr_ae ((Filter.EventuallyEq.rfl).sub hgAE)
  unfold StrongNativeLp at *
  rwa [← hEq]


open private q q3 from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity

private theorem StrongNativeLp.norm_tendsto {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {f : ℕ → S3 → V} {g : S3 → V} (hf : ∀ n, MemLp (f n) r σ) (hg : MemLp g r σ)
    (h : StrongNativeLp r f g) :
    Tendsto (fun n => eLpNorm (f n) r σ) atTop (𝓝 (eLpNorm g r σ)) := by
  let R : Lp V r σ → ℝ := fun z => dist z 0
  have hR : Continuous R := by
    have hi : Continuous (fun z : Lp V r σ => z) := continuous_id
    have h0 : Continuous (fun _ : Lp V r σ => (0 : Lp V r σ)) := continuous_const
    change Continuous (fun z : Lp V r σ => dist z (0 : Lp V r σ))
    exact hi.dist h0
  have hzero : ((0 : Lp V r σ) : S3 → V) =ᵐ[σ] (0 : S3 → V) := Lp.coeFn_zero V r σ
  have hRead {u : S3 → V} (hu : MemLp u r σ) :
      ENNReal.ofReal (R (hu.toLp u)) = eLpNorm u r σ := by
    unfold R
    rw [Lp.dist_def]
    have he : (⇑(hu.toLp u) - ⇑(0:Lp V r σ)) =ᵐ[σ] u := by
      filter_upwards [hu.coeFn_toLp,hzero] with p h1 h2
      change (hu.toLp u) p - (0:Lp V r σ) p = u p
      rw [h1,h2,Pi.zero_apply,sub_zero]
    rw [eLpNorm_congr_ae he, ENNReal.ofReal_toReal hu.eLpNorm_ne_top]
  have hC : Continuous (fun z : Lp V r σ => ENNReal.ofReal (R z)) :=
    ENNReal.continuous_ofReal.comp hR
  have hh := hC.continuousAt.tendsto.comp (h.toLp_tendsto hf hg)
  change Tendsto (fun n => ENNReal.ofReal (R ((hf n).toLp (f n)))) atTop
    (𝓝 (ENNReal.ofReal (R (hg.toLp g)))) at hh
  simpa only [hRead] using hh

private theorem StrongNativeLp.add {r : ℝ≥0∞} (hr : 1 ≤ r)
    {f v : ℕ → S3 → V} {g w : S3 → V}
    (h1 : StrongNativeLp r f g) (h2 : StrongNativeLp r v w) :
    StrongNativeLp r (fun n p => f n p + v n p) (fun p => g p + w p) := by
  have hLim : Tendsto (fun n => eLpNorm (fun p => f n p-g p) r σ + eLpNorm (fun p => v n p-w p) r σ)
      atTop (𝓝 0) := by simpa only [add_zero] using Filter.Tendsto.add h1 h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ => bot_le)
  intro n
  change eLpNorm (fun p => (f n p+v n p)-(g p+w p)) r σ ≤ _
  rw [show (fun p => (f n p+v n p)-(g p+w p)) = (fun p => f n p-g p)+(fun p => v n p-w p) from
    funext (fun p => by change _ = (f n p-g p)+(v n p-w p); abel)]
  exact eLpNorm_add_le hr

private theorem StrongNativeLp.sub' {r : ℝ≥0∞} (hr : 1 ≤ r)
    {f v : ℕ → S3 → V} {g w : S3 → V}
    (h1 : StrongNativeLp r f g) (h2 : StrongNativeLp r v w) :
    StrongNativeLp r (fun n p => f n p - v n p) (fun p => g p - w p) := by
  have hneg : StrongNativeLp r (fun n p => -v n p) (fun p => -w p) := by
    unfold StrongNativeLp at *
    have he (n : ℕ) : (fun p => -v n p - -w p) = -(fun p => v n p-w p) := by
      funext p
      change -v n p - -w p = -(v n p-w p)
      abel
    simp_rw [he, eLpNorm_neg]
    exact h2
  have ha : StrongNativeLp r (fun n p => f n p + -v n p) (fun p => g p + -w p) :=
    StrongNativeLp.add hr h1 hneg
  simpa only [sub_eq_add_neg] using ha


local instance : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (4:ℝ≥0∞) 4 2 := ⟨by
  change ((4:NNReal):ℝ≥0∞)⁻¹ + ((4:NNReal):ℝ≥0∞)⁻¹ = ((2:NNReal):ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by norm_num),← ENNReal.coe_inv (by norm_num),← ENNReal.coe_add]
  norm_num⟩

private def bracketHolder (u v : Lp V 4 σ) : Lp V 2 σ := bracket.holder 2 u v

private theorem bracketHolder_read {u v : S3 → V} (hu : MemLp u 4 σ) (hv : MemLp v 4 σ) :
    ⇑(bracketHolder (hu.toLp u) (hv.toLp v)) =ᵐ[σ] fun p => bracket (u p) (v p) := by
  have h := bracket.coeFn_holder (r := 2) (hu.toLp u) (hv.toLp v)
  refine h.trans ?_
  filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with p hx hy
  rw [hx,hy]

private theorem original_bracket_L4_has_L2 {u v : S3 → V}
    (hu : MemLp u 4 σ) (hv : MemLp v 4 σ) :
    MemLp (fun p => bracket (u p) (v p)) 2 σ :=
  (memLp_congr_ae (bracketHolder_read hu hv)).1 (Lp.memLp (bracketHolder (hu.toLp u) (hv.toLp v)))

private theorem bracketHolder_eq_toLp {u v : S3 → V} (hu : MemLp u 4 σ) (hv : MemLp v 4 σ) :
    bracketHolder (hu.toLp u) (hv.toLp v) =
      (original_bracket_L4_has_L2 hu hv).toLp (fun p => bracket (u p) (v p)) := by
  apply Lp.ext
  exact (bracketHolder_read hu hv).trans (original_bracket_L4_has_L2 hu hv).coeFn_toLp.symm

private theorem bracketHolder_tendsto {u v : ℕ → Lp V 4 σ} {x y : Lp V 4 σ}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun n => bracketHolder (u n) (v n)) atTop (𝓝 (bracketHolder x y)) := by
  let B : Lp V 4 σ →L[ℝ] Lp V 4 σ →L[ℝ] Lp V 2 σ := bracket.holderL σ 4 4 2
  have hB : Continuous (fun z : Lp V 4 σ × Lp V 4 σ => B z.1 z.2) :=
    (B.continuous.comp continuous_fst).clm_apply continuous_snd
  have hh := hB.continuousAt.tendsto.comp (hu.prodMk_nhds hv)
  change Tendsto (fun n => B (u n) (v n)) atTop (𝓝 (B x y)) at hh
  simpa only [B, ContinuousLinearMap.holderL_apply_apply, bracketHolder] using hh

private theorem original_bracket_strong_product {f v : ℕ → S3 → V} {g w : S3 → V}
    (hf : ∀ n, MemLp (f n) 4 σ) (hv : ∀ n, MemLp (v n) 4 σ)
    (hg : MemLp g 4 σ) (hw : MemLp w 4 σ)
    (h1 : StrongNativeLp 4 f g) (h2 : StrongNativeLp 4 v w) :
    StrongNativeLp 2 (fun n p => bracket (f n p) (v n p)) (fun p => bracket (g p) (w p)) := by
  apply StrongNativeLp.of_toLp_tendsto (fun n => original_bracket_L4_has_L2 (hf n) (hv n))
    (original_bracket_L4_has_L2 hg hw)
  have hh := bracketHolder_tendsto (h1.toLp_tendsto hf hg) (h2.toLp_tendsto hv hw)
  simp_rw [bracketHolder_eq_toLp] at hh
  exact hh


private theorem power_integral_tendsto {k : ℕ} (hk : 0 < k)
    {u : ℕ → S3 → V} {v : S3 → V}
    (hu : ∀ n, MemLp (u n) (k:ℝ≥0∞) σ) (hv : MemLp v (k:ℝ≥0∞) σ)
    (ht : StrongNativeLp (k:ℝ≥0∞) u v) :
    Tendsto (fun n => ∫ p : S3, ‖u n p‖^k ∂σ) atTop (𝓝 (∫ p : S3, ‖v p‖^k ∂σ)) := by
  let _ : Fact (1 ≤ (k:ℝ≥0∞)) := ⟨by
    exact_mod_cast (show 1 ≤ k from hk)⟩
  have h := ((ENNReal.continuousAt_toReal hv.eLpNorm_ne_top).tendsto.comp (ht.norm_tendsto hu hv)).pow k
  simpa only [Function.comp_apply, integral_norm_power_eq_toReal k hk.ne' hv,
    fun n => integral_norm_power_eq_toReal k hk.ne' (hu n)] using h

private theorem sum_power_integral_tendsto {J : Type*} [Fintype J] {k : ℕ} (hk : 0 < k)
    {u : ℕ → J → S3 → V} {v : J → S3 → V}
    (hu : ∀ n j, MemLp (u n j) (k:ℝ≥0∞) σ) (hv : ∀ j, MemLp (v j) (k:ℝ≥0∞) σ)
    (ht : ∀ j, StrongNativeLp (k:ℝ≥0∞) (fun n => u n j) (v j)) :
    Tendsto (fun n => ∫ p : S3, ∑ j : J, ‖u n j p‖^k ∂σ) atTop
      (𝓝 (∫ p : S3, ∑ j : J, ‖v j p‖^k ∂σ)) := by
  have hU (n : ℕ) : (∫ p : S3, ∑ j : J, ‖u n j p‖^k ∂σ) =
      ∑ j : J, ∫ p : S3, ‖u n j p‖^k ∂σ :=
    integral_finsetSum _ (fun j _ => normPower_integrable k hk.ne' (hu n j))
  have hV : (∫ p : S3, ∑ j : J, ‖v j p‖^k ∂σ) =
      ∑ j : J, ∫ p : S3, ‖v j p‖^k ∂σ :=
    integral_finsetSum _ (fun j _ => normPower_integrable k hk.ne' (hv j))
  simp_rw [hU,hV]
  exact tendsto_finsetSum _ (fun j _ => power_integral_tendsto hk (fun n => hu n j) (hv j) (ht j))

private theorem ordered_jet_power_integral_tendsto
    {u : ℕ → S3 → Fin 3 → Fin 3 → V} {v : S3 → Fin 3 → Fin 3 → V}
    (hu : ∀ n i j, MemLp (fun p => u n p i j) (2:ℝ≥0∞) σ)
    (hv : ∀ i j, MemLp (fun p => v p i j) (2:ℝ≥0∞) σ)
    (ht : ∀ i j, StrongNativeLp 2 (fun n p => u n p i j) (fun p => v p i j)) :
    Tendsto (fun n => ∫ p : S3, ∑ i : Fin 3, ∑ j : Fin 3, ‖u n p i j‖^2 ∂σ) atTop
      (𝓝 (∫ p : S3, ∑ i : Fin 3, ∑ j : Fin 3, ‖v p i j‖^2 ∂σ)) := by
  have hcast : ((2:ℕ):ℝ≥0∞) = (2:ℝ≥0∞) := by norm_num
  let u' (n : ℕ) (ij : Fin 3 × Fin 3) (p : S3) := u n p ij.1 ij.2
  let v' (ij : Fin 3 × Fin 3) (p : S3) := v p ij.1 ij.2
  have h := sum_power_integral_tendsto (k:=2) (by decide) (u:=u') (v:=v')
    (fun n ij => by rw [hcast]; exact hu n ij.1 ij.2)
    (fun ij => by rw [hcast]; exact hv ij.1 ij.2)
    (fun ij => by rw [hcast]; exact ht ij.1 ij.2)
  simpa only [u', v', Fintype.sum_prod_type] using h

private theorem oneForm_NormSq_ordered (b : Fin 3 → S3 → V) (p : S3) :
    sphereOneFormNormSq b p = ∑ j : Fin 3, ‖b j p‖^2 := by
  simp only [sphereOneFormNormSq, q3, q, Fin.sum_univ_three]

/-- On the original upstairs compact round sphere, genuinely weak ordered rows
are approximated by the displayed polynomial averaging, with exact weak
Coulomb transported to smooth trace zero. No original existence input is
silently replaced: this consumes the supplied weak co-closed branch. -/
theorem the_same_native_weak_coulomb_form_has_its_actual_smooth_small_branch_approximation :
    ExpectedWholeB2754 := by
  obtain ⟨_,η,_,hη,hB⟩ := the_same_native_smooth_small_coulomb_branch_has_its_actual_curvature_energy_estimate
  refine ⟨η/2,half_pos hη,?_⟩
  intro b D hb hD hweak hc
  let a (n : ℕ) (j : Fin 3) := average n (b j)
  have hs (n : ℕ) (j : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (a n j) :=
    average_intrinsically_smooth n ((hb j).integrable (by norm_num))
  have ht (n : ℕ) (p : S3) : ∑ i : Fin 3, sphereNabla (a n) p i i = 0 :=
    smooth_average_coclosed n (fun j => (hb j).integrable (by norm_num)) hc p
  have ha2 (n : ℕ) (j : Fin 3) : MemLp (a n j) 2 σ := (average_L2Contractive n (hb j)).1
  have ha2T (j : Fin 3) : StrongNativeLp 2 (fun n => a n j) (b j) := average_strong_L2 (hb j)
  let _ : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
  have ha4 (n : ℕ) (j : Fin 3) : MemLp (a n j) 4 σ :=
    ContinuousMap.memLp σ ℝ (⟨a n j,(hs n j).continuous⟩ : C(S3,V))
  have h4 (j : Fin 3) : MemLp (b j) 4 σ ∧ StrongNativeLp 4 (fun n => a n j) (b j) :=
    average_strong_L4_of_weak_rows hb hD hweak j
  have hJR (i j : Fin 3) : MemLp (fun p => weakRoundNabla b D p i j) 2 σ := weakNabla_memLp hb hD i j
  have hJ (n : ℕ) (i j : Fin 3) : MemLp (fun p => sphereNabla (a n) p i j) 2 σ := by
    exact (memLp_congr_ae (Filter.Eventually.of_forall (fun p : S3 =>
      smooth_average_nabla_exact n hb hD hweak p i j))).2 (average_L2Contractive n (hJR i j)).1
  have hJT (i j : Fin 3) : StrongNativeLp 2 (fun n p => sphereNabla (a n) p i j) (fun p => weakRoundNabla b D p i j) :=
    smooth_average_nabla_strong hb hD hweak i j
  have hBr (n : ℕ) (i j : Fin 3) : MemLp (fun p => bracket (a n i p) (a n j p)) 2 σ :=
    original_bracket_L4_has_L2 (ha4 n i) (ha4 n j)
  have hBrR (i j : Fin 3) : MemLp (fun p => bracket (b i p) (b j p)) 2 σ :=
    original_bracket_L4_has_L2 (h4 i).1 (h4 j).1
  have hBrT (i j : Fin 3) : StrongNativeLp 2 (fun n p => bracket (a n i p) (a n j p)) (fun p => bracket (b i p) (b j p)) :=
    original_bracket_strong_product (fun n => ha4 n i) (fun n => ha4 n j) (h4 i).1 (h4 j).1 (h4 i).2 (h4 j).2
  have hFR (i j : Fin 3) : MemLp (fun p => weakRoundCurvature b D p i j) 2 σ :=
    ((hJR i j).sub (hJR j i)).add (hBrR i j)
  have hF (n : ℕ) (i j : Fin 3) : MemLp (fun p => nativeCurvature (a n) p i j) 2 σ :=
    ((hJ n i j).sub (hJ n j i)).add (hBr n i j)
  have hFT (i j : Fin 3) : StrongNativeLp 2 (fun n p => nativeCurvature (a n) p i j)
      (fun p => weakRoundCurvature b D p i j) :=
    StrongNativeLp.add (by norm_num) (StrongNativeLp.sub' (by norm_num) (hJT i j) (hJT j i)) (hBrT i j)
  refine ⟨hs,ht,fun j => ⟨ha2T j,(h4 j).1,(h4 j).2⟩,hJT,hFT,?_⟩
  intro hsmall
  have hCast2 : ((2:ℕ):ℝ≥0∞) = (2:ℝ≥0∞) := by norm_num
  have hCast4 : ((4:ℕ):ℝ≥0∞) = (4:ℝ≥0∞) := by norm_num
  have hMass4 : Tendsto (fun n => nativeOneFormL4Mass (a n)) atTop (𝓝 (nativeOneFormL4Mass b)) := by
    exact sum_power_integral_tendsto (k:=4) (by decide) (u:=a) (v:=b)
      (fun n j => by rw [hCast4]; exact ha4 n j)
      (fun j => by rw [hCast4]; exact (h4 j).1)
      (fun j => by rw [hCast4]; exact (h4 j).2)
  have hMass2 := sum_power_integral_tendsto (k:=2) (by decide) (u:=a) (v:=b)
    (fun n j => by rw [hCast2]; exact ha2 n j)
    (fun j => by rw [hCast2]; exact hb j)
    (fun j => by rw [hCast2]; exact ha2T j)
  have hMassJ := ordered_jet_power_integral_tendsto hJ hJR hJT
  have eqJ (n : ℕ) : nativeH1Energy (a n) =
      (∫ p : S3, ∑ i : Fin 3, ∑ j : Fin 3, ‖sphereNabla (a n) p i j‖^2 ∂σ) +
      (∫ p : S3, ∑ j : Fin 3, ‖a n j p‖^2 ∂σ) := by
    simp_rw [nativeH1Energy, nativeH1Density,the_same_native_round_gradient_norm_is_its_actual_ordered_sum,
      oneForm_NormSq_ordered]
    exact integral_add
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => normPower_integrable 2 (by decide) (hJ n i j))
      (integrable_finsetSum _ fun j _ => normPower_integrable 2 (by decide) (ha2 n j))
  have eqJr : weakRoundEnergy b D =
      (∫ p : S3, ∑ i : Fin 3, ∑ j : Fin 3, ‖weakRoundNabla b D p i j‖^2 ∂σ) +
      (∫ p : S3, ∑ j : Fin 3, ‖b j p‖^2 ∂σ) :=
    integral_add
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => normPower_integrable 2 (by decide) (hJR i j))
      (integrable_finsetSum _ fun j _ => normPower_integrable 2 (by decide) (hb j))
  have hH : Tendsto (fun n => nativeH1Energy (a n)) atTop (𝓝 (weakRoundEnergy b D)) := by
    simp_rw [eqJ,eqJr]
    exact hMassJ.add hMass2
  have hMassF := ordered_jet_power_integral_tendsto hF hFR hFT
  have hFt : Tendsto (fun n => 4*(∫ p : S3, nativeNonlinearCurvatureDensity (a n) p ∂σ)) atTop
      (𝓝 (4*weakCurvatureEnergy b D)) := by
    simp_rw [nativeNonlinearCurvatureDensity, weakCurvatureEnergy, integral_const_mul]
    exact (hMassF.const_mul (1/2:ℝ)).const_mul 4
  have hLt : nativeOneFormL4Mass b < η := hsmall.trans_lt (half_lt_self hη)
  apply le_of_tendsto_of_tendsto hH hFt
  filter_upwards [hMass4.eventually (gt_mem_nhds hLt)] with n hn
  exact (hB (a n) (hs n)).2 (ht n) hn.le

end KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereWeakCoulombHasItsActualPolynomialApproximation
