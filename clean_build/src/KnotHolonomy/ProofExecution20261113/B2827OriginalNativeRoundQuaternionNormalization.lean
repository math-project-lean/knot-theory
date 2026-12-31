import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakSphereGaugeCubicReadsItsActualIntegralDegree

noncomputable section
open Set Filter MeasureTheory Metric
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SphereIntegration (E4 sphereSurfaceMeasure)
open OriginalNativeWeakSphereGaugeCubicReadsItsActualIntegralDegree (HasOriginalNativeGaugeRows)
open scoped ContDiff ENNReal NNReal InnerProductSpace BigOperators _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 6144
set_option maxHeartbeats 5500000

namespace KnotHolonomy.ProofExecution20261113.B2827OriginalNativeRoundQuaternionNormalization

local notation "μ" => (sphereSurfaceMeasure : Measure S3)
local notation "X" => OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.X
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
local instance : CompactSpace S3 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E4) 1)

open private averageOnNativeSphere averageOnNativeSphere_eq ambientKernelExtension
  ambientKernelExtension_trace ambientKernelExtension_contDiff ambientPolynomial_has_exact_gauge_rows
  averageOnNativeSphere_continuous averageOnNativeSphere_sub averageOnNativeSphere_uniform
  normPower_integrable eLpNorm_power_eq_real_integral Lp_dist_eq_toReal
  StrongNativeConvergence StrongNativeConvergence.lower StrongNativeConvergence.add
  strong_infinity_of_uniform strong_native_bilin strong_native_clm native_basis_reconstruct unitRadial unitRadial_norm unitRadial_contDiffOn
  unitRadial_native_fderiv native_unit_normalize_smoothAt native_index_shift_tendsto from
  KnotHolonomy.ProofExecution20261113.OriginalNativeWeakSphereGaugeCubicReadsItsActualIntegralDegree
open private normalizedKernel normalizedKernel_nonneg normalizedKernel_integrable_right
  normalizedKernel_row_mass normalizedKernel_column_mass weighted_product_integrable
  normWeight_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereWeakCoulombHasItsActualPolynomialApproximation
open private Xd_integral_zero from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity

private theorem actual_kernel_tangent_power_nonnegative {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m)
    {k : ℕ} (hk : k = 2 ∨ k = 4) :
    0 ≤ a ^ k - (k : ℝ) * m ^ (k-1) * a + ((k : ℝ) * m ^ (k-1) * m - m ^ k) := by
  rcases hk with rfl | rfl
  · norm_num
    nlinarith only [sq_nonneg (a-m)]
  · have h : 0 ≤ (a-m)^2 * (a^2 + 2*a*m + 3*m^2) := by positivity
    convert h using 1 <;> norm_num <;> ring

private theorem actual_kernel_exponents {k : ℕ} (hk : k = 2 ∨ k = 4) :
    1 ≤ (k : ℝ≥0∞) := by rcases hk with rfl | rfl <;> norm_num

private theorem actual_kernel_exponents_ne_zero {k : ℕ} (hk : k = 2 ∨ k = 4) :
    k ≠ 0 := by rcases hk with rfl | rfl <;> decide

/-- Pointwise Jensen for the SAME Haar kernel used by the original weak degree,
with the two exponents required by the actual Hessian chain. -/
private theorem actualHaarKernel_pointwise_power {k : ℕ} (hk : k = 2 ∨ k = 4)
    (n : ℕ) {f : S3 → E4} (hf : MemLp f (k : ℝ≥0∞) μ) (p : S3) :
    ‖averageOnNativeSphere n f p‖ ^ k ≤
      ∫ q : S3, normalizedKernel n p q * ‖f q‖ ^ k ∂μ := by
  let w (q : S3) := normalizedKernel n p q
  let a (q : S3) := ‖f q‖
  let m := ∫ q : S3, w q * a q ∂μ
  let t : ℝ := (k : ℝ) * m ^ (k-1)
  have hi : Integrable f μ := hf.integrable (actual_kernel_exponents hk)
  have hm0 : 0 ≤ m := integral_nonneg fun q =>
    mul_nonneg (normalizedKernel_nonneg n p q) (norm_nonneg _)
  have hA : ‖averageOnNativeSphere n f p‖ ≤ m := by
    calc
      _ ≤ ∫ q : S3, ‖w q • f q‖ ∂μ := norm_integral_le_integral_norm _
      _ = m := by
        apply integral_congr_ae
        filter_upwards [] with q
        rw [norm_smul, Real.norm_of_nonneg (normalizedKernel_nonneg n p q)]
  have hWk : Integrable (fun q : S3 => w q * a q ^ k) μ :=
    normWeight_integrable (normPower_integrable k (actual_kernel_exponents_ne_zero hk) hf) n p
  have hW1 : Integrable (fun q : S3 => w q * a q) μ :=
    normWeight_integrable hi.norm n p
  have hW0 : Integrable w μ := normalizedKernel_integrable_right n p
  have hPos (q : S3) : 0 ≤ w q * a q ^ k - t * (w q * a q) + (t*m-m^k) * w q := by
    have h := actual_kernel_tangent_power_nonnegative (norm_nonneg (f q)) hm0 hk
    have h' := mul_nonneg (normalizedKernel_nonneg n p q) h
    change 0 ≤ w q * (a q ^ k - t * a q + (t*m-m^k)) at h'
    convert h' using 1 <;> ring
  have hI : 0 ≤ (∫ q : S3, w q * a q ^ k - t * (w q * a q) + (t*m-m^k) * w q ∂μ) :=
    integral_nonneg hPos
  let Pk (q : S3) := w q * a q ^ k
  let P1 (q : S3) := t * (w q * a q)
  let P0 (q : S3) := (t*m-m^k) * w q
  have hPk : Integrable Pk μ := hWk
  have hP1 : Integrable P1 μ := hW1.const_mul _
  have hP0 : Integrable P0 μ := hW0.const_mul _
  change 0 ≤ (∫ q : S3, (Pk-P1) q + P0 q ∂μ) at hI
  rw [integral_add (hPk.sub hP1) hP0] at hI
  change 0 ≤ (∫ q : S3, Pk q-P1 q ∂μ) + (∫ q : S3, P0 q ∂μ) at hI
  rw [integral_sub hPk hP1] at hI
  simp only [Pk, P1, P0, integral_const_mul,
    show (∫ q : S3, w q ∂μ) = 1 from normalizedKernel_row_mass n p] at hI
  change 0 ≤ (∫ q : S3, w q * a q ^ k ∂μ) - t*m + (t*m-m^k)*1 at hI
  exact (pow_le_pow_left₀ (norm_nonneg _) hA k).trans (by linarith only [hI])

/-- Both actual kernel mass rows are used: Jensen on rows, Fubini on columns. -/
theorem actualOriginalHaar_is_contractive_in_H2_and_jetL4 {k : ℕ}
    (hk : k = 2 ∨ k = 4) (n : ℕ) {f : S3 → E4} (hf : MemLp f (k : ℝ≥0∞) μ) :
    MemLp (averageOnNativeSphere n f) (k : ℝ≥0∞) μ ∧
      eLpNorm (averageOnNativeSphere n f) (k : ℝ≥0∞) μ ≤ eLpNorm f (k : ℝ≥0∞) μ := by
  let _ : Fact (1 ≤ (k : ℝ≥0∞)) := ⟨actual_kernel_exponents hk⟩
  have hC : Continuous (averageOnNativeSphere n f) :=
    averageOnNativeSphere_continuous n (hf.integrable (actual_kernel_exponents hk))
  have ha : MemLp (averageOnNativeSphere n f) (k : ℝ≥0∞) μ :=
    ContinuousMap.memLp μ ℝ (⟨averageOnNativeSphere n f,hC⟩ : C(S3,E4))
  refine ⟨ha,?_⟩
  let G (p q : S3) := normalizedKernel n p q * ‖f q‖^k
  have hk0 := actual_kernel_exponents_ne_zero hk
  have hG : Integrable (Function.uncurry G) (Measure.prod μ μ) :=
    weighted_product_integrable n (normPower_integrable k hk0 hf)
  have hBound : (∫ p : S3, ‖averageOnNativeSphere n f p‖^k ∂μ) ≤
      ∫ q : S3, ‖f q‖^k ∂μ := by
    calc
      _ ≤ ∫ p : S3, ∫ q : S3, G p q ∂μ ∂μ :=
        integral_mono (normPower_integrable k hk0 ha) hG.integral_prod_left
          (actualHaarKernel_pointwise_power hk n hf)
      _ = ∫ q : S3, ∫ p : S3, G p q ∂μ ∂μ := integral_integral_swap hG
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with q
        simp_rw [G]
        rw [integral_mul_const, normalizedKernel_column_mass, one_mul]
  have hp : eLpNorm (averageOnNativeSphere n f) (k : ℝ≥0∞) μ ^ k ≤
      eLpNorm f (k : ℝ≥0∞) μ ^ k := by
    rw [eLpNorm_power_eq_real_integral k hk0 ha, eLpNorm_power_eq_real_integral k hk0 hf]
    exact ENNReal.ofReal_le_ofReal hBound
  have hpr := ENNReal.toReal_mono (ENNReal.pow_ne_top hf.eLpNorm_ne_top) hp
  rw [ENNReal.toReal_pow, ENNReal.toReal_pow] at hpr
  have hreal := (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg hk0).1 hpr
  exact (ENNReal.toReal_le_toReal ha.eLpNorm_ne_top hf.eLpNorm_ne_top).1 hreal

private theorem actual_uniform_strong_native {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {u : ℕ → S3 → Y} {v : S3 → Y}
    {k : ℕ} (hk : k ≠ 0) (hu : ∀ n, Continuous (u n)) (hv : Continuous v)
    (h : TendstoUniformly u v atTop) : StrongNativeConvergence (k : ℝ≥0∞) u v := by
  let S : ℝ≥0∞ := μ univ ^ (1/(k:ℝ))
  have hkR : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hS : S ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top μ univ)).ne
  refine ENNReal.tendsto_nhds_zero.2 (fun ε hε => ?_)
  by_cases hεt : ε = ⊤
  · rw [hεt]; exact Filter.Eventually.of_forall (fun _ => le_top)
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  let δ := ε.toReal / (S.toReal+1)
  have hδ : 0 < δ := div_pos hεr (by positivity)
  filter_upwards [Metric.tendstoUniformly_iff.mp h δ hδ] with n hn
  have hd p : ‖u n p-v p‖ ≤ δ := by
    have hh := hn p
    rw [dist_comm, dist_eq_norm] at hh
    exact hh.le
  have hEst : eLpNorm (fun p => u n p-v p) (k : ℝ≥0∞) μ ≤ S*ENNReal.ofReal δ := by
    have hMeas : AEStronglyMeasurable (fun p => u n p-v p) μ :=
      ((hu n).sub hv).aestronglyMeasurable
    simpa only [S, ENNReal.toReal_natCast, one_div] using
      eLpNorm_le_of_ae_bound (p:=(k : ℝ≥0∞)) hMeas (Filter.Eventually.of_forall hd)
  refine hEst.trans ((ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hS ENNReal.ofReal_ne_top) hεt).1 ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le]
  have he : (S.toReal+1)*δ = ε.toReal := by
    dsimp [δ]
    field_simp [show S.toReal+1 ≠ 0 by positivity]
  nlinarith [hδ.le]

/-- Strong limits of the original SAME averaging sequence, not a new
approximation choice at either derivative level. -/
theorem actualOriginalHaar_strong_H2_and_jetL4 {k : ℕ}
    (hk : k = 2 ∨ k = 4) {f : S3 → E4} (hf : MemLp f (k : ℝ≥0∞) μ) :
    StrongNativeConvergence (k : ℝ≥0∞) (fun n => averageOnNativeSphere n f) f := by
  let _ : Fact (1 ≤ (k : ℝ≥0∞)) := ⟨actual_kernel_exponents hk⟩
  have h1 := actual_kernel_exponents hk
  have hA (n : ℕ) := (actualOriginalHaar_is_contractive_in_H2_and_jetL4 hk n hf).1
  refine ENNReal.tendsto_nhds_zero.2 (fun ε hε => ?_)
  by_cases hεt : ε = ⊤
  · rw [hεt]; exact Filter.Eventually.of_forall (fun _ => le_top)
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  let δ := ε.toReal/4
  have hδ : 0 < δ := by positivity
  have hd := ContinuousMap.toLp_denseRange E4 μ (p:=(k : ℝ≥0∞)) ℝ (by simp)
  obtain ⟨g,hg⟩ := Metric.denseRange_iff.mp hd (hf.toLp f) δ hδ
  have hgM : MemLp (fun p => g p) (k : ℝ≥0∞) μ := ContinuousMap.memLp μ ℝ g
  have hcLp : (ContinuousMap.toLp (k : ℝ≥0∞) μ ℝ) g = hgM.toLp (⇑g) := by
    apply Lp.ext
    have hh : ⇑((ContinuousMap.toLp (k : ℝ≥0∞) μ ℝ) g) =ᵐ[μ] ⇑g := ContinuousMap.coeFn_toLp μ g
    exact hh.trans hgM.coeFn_toLp.symm
  rw [hcLp] at hg
  have hgDist : eLpNorm (fun p => f p-g p) (k : ℝ≥0∞) μ < ENNReal.ofReal δ := by
    apply (ENNReal.toReal_lt_toReal (hf.sub hgM).eLpNorm_ne_top ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal hδ.le]
    change (eLpNorm (fun p => f p-g p) (k : ℝ≥0∞) μ).toReal < δ
    exact (Lp_dist_eq_toReal hf hgM) ▸ hg
  have hgDist' : eLpNorm (fun p => g p-f p) (k : ℝ≥0∞) μ < ENNReal.ofReal δ := by
    rw [show (fun p => g p-f p) = -(fun p => f p-g p) from funext (fun p => by simp), eLpNorm_neg]
    exact hgDist
  have hG (n : ℕ) := (actualOriginalHaar_is_contractive_in_H2_and_jetL4 hk n hgM).1
  have hGl := actual_uniform_strong_native (actual_kernel_exponents_ne_zero hk)
    (fun n => averageOnNativeSphere_continuous n (hgM.integrable h1)) g.continuous
      (averageOnNativeSphere_uniform g.continuous)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hGl (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)] with n hn
  let a := fun p => averageOnNativeSphere n f p-averageOnNativeSphere n g p
  let b := fun p => averageOnNativeSphere n g p-g p
  let c := fun p => g p-f p
  have ha1 : MemLp a (k : ℝ≥0∞) μ := (hA n).sub (hG n)
  have hb1 : MemLp b (k : ℝ≥0∞) μ := (hG n).sub hgM
  have hc1 : MemLp c (k : ℝ≥0∞) μ := hgM.sub hf
  have ha : eLpNorm a (k : ℝ≥0∞) μ ≤ ENNReal.ofReal δ := by
    rw [show a = averageOnNativeSphere n (fun p => f p-g p) from
      (averageOnNativeSphere_sub n (hf.integrable h1) (hgM.integrable h1)).symm]
    exact (actualOriginalHaar_is_contractive_in_H2_and_jetL4 hk n (hf.sub hgM)).2.trans hgDist.le
  have hTri : eLpNorm (fun p => averageOnNativeSphere n f p-f p) (k : ℝ≥0∞) μ ≤
      eLpNorm a (k : ℝ≥0∞) μ + eLpNorm b (k : ℝ≥0∞) μ + eLpNorm c (k : ℝ≥0∞) μ := by
    rw [show (fun p => averageOnNativeSphere n f p-f p) = (a+b)+c from funext (fun p => by
      change _ = (averageOnNativeSphere n f p-averageOnNativeSphere n g p)+
        (averageOnNativeSphere n g p-g p)+(g p-f p)
      abel)]
    have e1 : eLpNorm ((a+b)+c) (k : ℝ≥0∞) μ ≤ eLpNorm (a+b) (k : ℝ≥0∞) μ + eLpNorm c (k : ℝ≥0∞) μ :=
      eLpNorm_add_le h1
    have e2 : eLpNorm (a+b) (k : ℝ≥0∞) μ ≤ eLpNorm a (k : ℝ≥0∞) μ + eLpNorm b (k : ℝ≥0∞) μ :=
      eLpNorm_add_le h1
    exact e1.trans (add_le_add_left e2 (eLpNorm c (k : ℝ≥0∞) μ))
  have hR : ENNReal.ofReal δ+ENNReal.ofReal δ+ENNReal.ofReal δ ≤ ε := by
    rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (add_nonneg hδ.le hδ.le) hδ.le]
    have hn : δ+δ+δ ≤ ε.toReal := by dsimp [δ]; linarith
    exact (ENNReal.ofReal_le_ofReal hn).trans_eq (ENNReal.ofReal_toReal hεt)
  exact hTri.trans ((add_le_add (add_le_add ha hn) hgDist'.le).trans hR)


private def normalizationSafeSq (x : E4) : ℝ :=
  ‖x‖^2 + (1-Real.smoothTransition (64*‖x‖^2-1))

private theorem normalizationSafeSq_pos (x : E4) : 0 < normalizationSafeSq x := by
  by_cases hx : x = 0
  · subst x
    have h₀ : Real.smoothTransition (-1) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    simpa [normalizationSafeSq,h₀]
  · unfold normalizationSafeSq
    exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hx) 2)
      (sub_nonneg.mpr (Real.smoothTransition.le_one _))

/-- An everywhere smooth auxiliary, with EXACT value and jets of the original
normalization on the nonzero band where it is used. -/
def smoothOriginalNormalization (x : E4) : E4 :=
  (Real.sqrt (normalizationSafeSq x))⁻¹ • x

theorem smoothOriginalNormalization_smooth :
    ContDiff ℝ ∞ smoothOriginalNormalization := by
  have hx : ContDiff ℝ ∞ (fun x : E4 => ‖x‖^2) := contDiff_id.norm_sq ℝ
  have hSq : ContDiff ℝ ∞ normalizationSafeSq :=
    hx.add (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul hx).sub contDiff_const)))
  have hSqrt : ContDiff ℝ ∞ (fun x => Real.sqrt (normalizationSafeSq x)) :=
    hSq.sqrt (fun x => (normalizationSafeSq_pos x).ne')
  exact (hSqrt.inv fun x => (Real.sqrt_pos.2 (normalizationSafeSq_pos x)).ne').smul contDiff_id

theorem smoothOriginalNormalization_is_original {x : E4} (hx : (1/4 : ℝ) < ‖x‖) :
    smoothOriginalNormalization x = unitRadial x := by
  have hArg : 1 ≤ 64*‖x‖^2-1 := by nlinarith [sq_nonneg (‖x‖-1/4)]
  rw [smoothOriginalNormalization,normalizationSafeSq,Real.smoothTransition.one_of_one_le hArg,sub_self,
    add_zero,Real.sqrt_sq (norm_nonneg _),unitRadial]

theorem smoothOriginalNormalization_derivative_is_original {x : E4} (hx : (1/4 : ℝ) < ‖x‖) :
    fderiv ℝ smoothOriginalNormalization x = fderiv ℝ unitRadial x := by
  have hMem : ∀ᶠ z in 𝓝 x, (1/4 : ℝ) < ‖z‖ :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hx
  have he : smoothOriginalNormalization =ᶠ[𝓝 x] unitRadial :=
    hMem.mono fun _ hz => smoothOriginalNormalization_is_original hz
  exact he.fderiv_eq

private theorem smoothRoundAmbientIBP (u : E4 → E4) (hu : ContDiff ℝ ∞ u) :
    HasOriginalNativeGaugeRows (fun p => u (p : E4))
      (fun i p => fderiv ℝ u (p : E4) (X i p)) := by
  intro i φ hφ
  let dφ (p : S3) := fderiv ℝ φ (p : E4) (X i p)
  let du (p : S3) := fderiv ℝ u (p : E4) (X i p)
  have cdφ : Continuous dφ :=
    (((hφ.fderiv_right (m:=∞) (by simp)).continuous).comp continuous_subtype_val).clm_apply
      ((X i).continuous.comp continuous_subtype_val)
  have cdu : Continuous du :=
    (((hu.fderiv_right (m:=∞) (by simp)).continuous).comp continuous_subtype_val).clm_apply
      ((X i).continuous.comp continuous_subtype_val)
  have h₁ : Integrable (fun p : S3 => φ p • du p) μ :=
    ((hφ.continuous.comp continuous_subtype_val).smul cdu).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun p : S3 => dφ p • u p) μ :=
    (cdφ.smul (hu.continuous.comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  ext k
  let L : E4 →L[ℝ] ℝ := EuclideanSpace.proj k
  change L (∫ p : S3, φ p • du p ∂μ) = L (-(∫ p : S3, dφ p • u p ∂μ))
  rw [map_neg, ← L.integral_comp_comm h₁, ← L.integral_comp_comm h₂]
  have hψ : ContDiff ℝ ∞ (fun x => φ x * L (u x)) := hφ.mul (L.contDiff.comp hu)
  have hZ := Xd_integral_zero i hψ
  have hid (p : S3) :
      fderiv ℝ (fun x => φ x * L (u x)) (p : E4) (X i p) =
        L (φ p • du p) + L (dφ p • u p) := by
    have hF := ((hφ.differentiable (by simp) (p : E4)).hasFDerivAt.mul
      (L.hasFDerivAt.comp (p : E4) (hu.differentiable (by simp) (p : E4)).hasFDerivAt)).fderiv
    change (fderiv ℝ (φ * (⇑L ∘ u)) (p : E4)) (X i p) = _
    rw [hF]
    simp only [Function.comp_apply,map_smul,ContinuousLinearMap.comp_apply,
      _root_.smul_apply, _root_.add_apply, dφ, du, smul_eq_mul, mul_comm]
  change (∫ p : S3, fderiv ℝ (fun x => φ x * L (u x)) (p : E4) (X i p) ∂μ) = 0 at hZ
  simp_rw [hid] at hZ
  rw [integral_add (L.integrable_comp h₁) (L.integrable_comp h₂)] at hZ
  exact eq_neg_of_add_eq_zero_left hZ


local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (∞ : ℝ≥0∞) 2 2 := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (∞ : ℝ≥0∞) 4 4 := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
  change ((4:ℝ≥0) : ℝ≥0∞)⁻¹ + ((4:ℝ≥0) : ℝ≥0∞)⁻¹ = ((2:ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by norm_num),← ENNReal.coe_inv (by norm_num),← ENNReal.coe_add]
  norm_num⟩

private theorem actual_uniform_continuous_coeff {Y : Type*} [NormedAddCommGroup Y]
    {u : ℕ → S3 → E4} {v : S3 → E4} (hv : Continuous v)
    {L : E4 → Y} (hL : Continuous L) (h : TendstoUniformly u v atTop) :
    TendstoUniformly (fun n p => L (u n p)) (fun p => L (v p)) atTop := by
  let C : C(S3,E4) := ⟨v,hv⟩
  let K := Metric.closedBall (0 : E4) (‖C‖+1)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hvK (p : S3) : v p ∈ K := by
    change dist (v p) 0 ≤ ‖C‖+1
    rw [dist_zero_right]
    exact (ContinuousMap.norm_coe_le_norm C p).trans (by linarith)
  have hUC := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hL.continuousOn)
  refine Metric.tendstoUniformly_iff.2 (fun ε hε => ?_)
  obtain ⟨δ,hδ,hmod⟩ := hUC ε hε
  filter_upwards [Metric.tendstoUniformly_iff.1 h (min δ 1) (lt_min hδ zero_lt_one)] with n hn p
  have hp := hn p
  have hpK : u n p ∈ K := by
    change dist (u n p) 0 ≤ ‖C‖+1
    have hpm : dist (u n p) (v p) < min δ 1 := by simpa only [dist_comm] using hp
    have hm : dist (u n p) (v p) ≤ 1 := hpm.le.trans (min_le_right _ _)
    have hC : dist (v p) 0 ≤ ‖C‖ := by
      rw [dist_zero_right]
      exact ContinuousMap.norm_coe_le_norm C p
    exact (dist_triangle _ (v p) _).trans (by linarith)
  exact hmod (v p) (hvK p) (u n p) hpK (hp.trans_le (min_le_left _ _))

private theorem actual_strong_native_integral_test {u : ℕ → S3 → E4} {v : S3 → E4}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞)) (hu : ∀ n, MemLp (u n) p μ) (hv : MemLp v p μ)
    (h : StrongNativeConvergence p u v) (φ : S3 → ℝ) (hφ : Continuous φ) :
    Tendsto (fun n => ∫ a, φ a • u n a ∂μ) atTop (𝓝 (∫ a, φ a • v a ∂μ)) := by
  have h1p : 1 ≤ p := Fact.out
  have h'u n : MemLp (u n) 1 μ := (hu n).mono_exponent h1p
  have h'v : MemLp v 1 μ := hv.mono_exponent h1p
  have h' := StrongNativeConvergence.lower (p:=1) (q:=p) (by norm_num) hp h1p hu hv h
  let _ : ENNReal.HolderTriple (∞ : ℝ≥0∞) 1 1 := ⟨by norm_num⟩
  let E : ℝ →L[ℝ] E4 →L[ℝ] E4 := (ContinuousLinearMap.lsmul ℝ ℝ)
  have hφTop : MemLp φ ∞ μ := ContinuousMap.memLp μ ℝ (⟨φ,hφ⟩ : C(S3,ℝ))
  have hφT : StrongNativeConvergence (∞ : ℝ≥0∞) (fun _ : ℕ => φ) φ := by
    simp only [StrongNativeConvergence,sub_self]
    change Tendsto (fun _ : ℕ => eLpNorm (0 : S3 → ℝ) ∞ μ) atTop (𝓝 0)
    rw [eLpNorm_zero]
    exact tendsto_const_nhds
  obtain ⟨hL,_,hLim⟩ := strong_native_bilin E (p:=(∞ : ℝ≥0∞)) (q:=1) (r:=1) (fun _ => hφTop) h'u hφTop h'v hφT h'
  exact tendsto_integral_of_L1' (fun a => φ a • v a)
    (Filter.Eventually.of_forall fun n => (memLp_one_iff_integrable).mp (hL n)) hLim

private theorem actual_weak_round_rows_closed_under_strong {U : ℕ → S3 → E4} {V : S3 → E4}
    {D : ℕ → Fin 3 → S3 → E4} {Q : Fin 3 → S3 → E4}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ (∞ : ℝ≥0∞)) (hq : q ≠ (∞ : ℝ≥0∞))
    (hUm : ∀ n, MemLp (U n) p μ) (hVm : MemLp V p μ) (hDm : ∀ n i, MemLp (D n i) q μ)
    (hQm : ∀ i, MemLp (Q i) q μ)
    (hU : StrongNativeConvergence p U V) (hD : ∀ i, StrongNativeConvergence q (fun n => D n i) (Q i))
    (h : ∀ n, HasOriginalNativeGaugeRows (U n) (D n)) :
    HasOriginalNativeGaugeRows V Q := by
  intro i φ hφ
  let τ (p : S3) := fderiv ℝ φ (p : E4) (X i p)
  have hτ : Continuous τ :=
    (((hφ.fderiv_right (m:=∞) (by simp)).continuous).comp continuous_subtype_val).clm_apply
      ((X i).continuous.comp continuous_subtype_val)
  have hLT := actual_strong_native_integral_test hq (fun n => hDm n i) (hQm i) (hD i)
    (fun p : S3 => φ p) (hφ.continuous.comp continuous_subtype_val)
  have hRT := (actual_strong_native_integral_test hp hUm hVm hU τ hτ).neg
  exact tendsto_nhds_unique hLT (hRT.congr fun n => (h n i φ hφ).symm)

def actualNormalizeFirst (R : S3 → E4) (D : Fin 3 → S3 → E4) (i : Fin 3) (p : S3) : E4 :=
  fderiv ℝ smoothOriginalNormalization (R p) (D i p)

def actualNormalizeSecond (R : S3 → E4) (D : Fin 3 → S3 → E4)
    (Q : Fin 3 → Fin 3 → S3 → E4) (i j : Fin 3) (p : S3) : E4 :=
  fderiv ℝ (fderiv ℝ smoothOriginalNormalization) (R p) (D i p) (D j p) +
    fderiv ℝ smoothOriginalNormalization (R p) (Q i j p)


private theorem strongNativeL4_actual_finite_sum {Y : Type*} [NormedAddCommGroup Y] {J : Type*}
    (s : Finset J) {f : J → ℕ → S3 → Y} {g : J → S3 → Y}
    (h : ∀ j ∈ s, (∀ n, MemLp (f j n) 4 μ) ∧ MemLp (g j) 4 μ ∧
      StrongNativeConvergence 4 (f j) (g j)) :
    (∀ n, MemLp (fun p => ∑ j ∈ s, f j n p) 4 μ) ∧
      MemLp (fun p => ∑ j ∈ s, g j p) 4 μ ∧
      StrongNativeConvergence 4 (fun n p => ∑ j ∈ s, f j n p) (fun p => ∑ j ∈ s, g j p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_,?_,?_⟩
    · intro n
      simp only [Finset.sum_empty]
      exact (MemLp.zero : MemLp (0 : S3 → Y) 4 μ)
    · simp only [Finset.sum_empty]
      exact (MemLp.zero : MemLp (0 : S3 → Y) 4 μ)
    · simp only [StrongNativeConvergence,Finset.sum_empty,sub_self]
      change Tendsto (fun _ : ℕ => eLpNorm (0 : S3 → Y) 4 μ) atTop (𝓝 0)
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
        StrongNativeConvergence.add (by norm_num : (1:ℝ≥0∞) ≤ 4) hTj hTs

/-- No presumed approximation of either jet. Both weak orders are obtained
from the same native Haar polynomials, original ordered X, and actual L⁴×L⁴
contraction through the Hessian term. The source stays on the genuine S³. -/
theorem the_same_native_round_quaternion_normalization_has_its_actual_two_weak_rows
    (R : S3 → E4) (D : Fin 3 → S3 → E4) (Q : Fin 3 → Fin 3 → S3 → E4)
    (hR : Continuous R) (h₀ : ∀ p, (1/2 : ℝ) ≤ ‖R p‖)
    (hD : ∀ i, MemLp (D i) 4 μ) (hQ : ∀ i j, MemLp (Q i j) 2 μ)
    (w1 : HasOriginalNativeGaugeRows R D)
    (w2 : ∀ j, HasOriginalNativeGaugeRows (D j) (fun i => Q i j)) :
    let f := fun p => smoothOriginalNormalization (R p)
    let d := actualNormalizeFirst R D
    let q := actualNormalizeSecond R D Q
    Continuous f ∧ (∀ p, ‖f p‖ = 1) ∧ (∀ i, MemLp (d i) 4 μ) ∧
      (∀ i j, MemLp (q i j) 2 μ) ∧ HasOriginalNativeGaugeRows f d ∧
      (∀ j, HasOriginalNativeGaugeRows (d j) (fun i => q i j)) := by
  let N := smoothOriginalNormalization
  have cs : ContDiff ℝ ∞ N := smoothOriginalNormalization_smooth
  have cs₁ : ContDiff ℝ ∞ (fderiv ℝ N) := cs.fderiv_right (m:=∞) (by simp)
  have cs₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ N)) := cs₁.fderiv_right (m:=∞) (by simp)
  have iR : Integrable R μ := hR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iD j : Integrable (D j) μ := (hD j).integrable (by norm_num)
  let A (n : ℕ) := ambientKernelExtension n R
  let G (n : ℕ) (i : Fin 3) := ambientKernelExtension n (D i)
  let L (n : ℕ) (i j : Fin 3) (p : S3) := averageOnNativeSphere n (Q i j) p
  let F (n : ℕ) : E4 → E4 := N ∘ A n
  let B (n : ℕ) (j : Fin 3) (x : E4) := fderiv ℝ N (A n x) (G n j x)
  have sA n : ContDiff ℝ ∞ (A n) := ambientKernelExtension_contDiff n iR
  have sG n j : ContDiff ℝ ∞ (G n j) := ambientKernelExtension_contDiff n (iD j)
  have sF n : ContDiff ℝ ∞ (F n) := cs.comp (sA n)
  have sB n j : ContDiff ℝ ∞ (B n j) := (cs₁.comp (sA n)).clm_apply (sG n j)
  have trans₁ n i (p : S3) : fderiv ℝ (A n) (p : E4) (X i p) = G n i p := by
    change fderiv ℝ (ambientKernelExtension n R) (p : E4) (X i p) =
      ambientKernelExtension n (D i) (p : E4)
    rw [ambientKernelExtension_trace]
    exact ambientPolynomial_has_exact_gauge_rows n iR w1 p i
  have trans₂ n i j (p : S3) : fderiv ℝ (G n j) (p : E4) (X i p) = L n i j p := by
    exact ambientPolynomial_has_exact_gauge_rows n (iD j) (w2 j) p i
  have row₁ n i (p : S3) : fderiv ℝ (F n) (p : E4) (X i p) = B n i p := by
    change fderiv ℝ (N ∘ A n) (p : E4) (X i p) = _
    rw [fderiv_comp (p : E4) (cs.differentiable (by simp) _) ((sA n).differentiable (by simp) _)]
    rw [ContinuousLinearMap.comp_apply,trans₁]
  let C (n : ℕ) (i j : Fin 3) (p : S3) :=
    fderiv ℝ (fderiv ℝ N) (A n p) (G n i p) (G n j p) + fderiv ℝ N (A n p) (L n i j p)
  have row₂ n i j (p : S3) : fderiv ℝ (B n j) (p : E4) (X i p) = C n i j p := by
    change fderiv ℝ (fun x => (fderiv ℝ N ∘ A n) x (G n j x)) (p : E4) (X i p) = _
    rw [fderiv_clm_apply ((cs₁.comp (sA n)).differentiable (by simp) _)
      ((sG n j).differentiable (by simp) _)]
    rw [fderiv_comp (p : E4) (cs₁.differentiable (by simp) _) ((sA n).differentiable (by simp) _)]
    simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      Function.comp_apply,trans₁,trans₂,C]
    abel
  have hAR : TendstoUniformly (fun n (p : S3) => A n p) R atTop := by
    simpa only [A,ambientKernelExtension_trace] using averageOnNativeSphere_uniform hR
  have hG n i : MemLp (fun p : S3 => G n i p) 4 μ := by
    simp only [G,ambientKernelExtension_trace]
    exact (actualOriginalHaar_is_contractive_in_H2_and_jetL4 (k:=4) (Or.inr rfl) n
      (by simpa using hD i)).1
  have hGstrong i : StrongNativeConvergence 4 (fun n (p : S3) => G n i p) (D i) := by
    simp only [G,ambientKernelExtension_trace]
    simpa using actualOriginalHaar_strong_H2_and_jetL4 (k:=4) (Or.inr rfl)
      (by simpa using hD i)
  have hLm n i j : MemLp (L n i j) 2 μ :=
    (by simpa using (actualOriginalHaar_is_contractive_in_H2_and_jetL4 (k:=2) (Or.inl rfl) n
      (by simpa using hQ i j)).1)
  have hLstrong i j : StrongNativeConvergence 2 (fun n => L n i j) (Q i j) := by
    simpa [L] using actualOriginalHaar_strong_H2_and_jetL4 (k:=2) (Or.inl rfl) (by simpa using hQ i j)
  have sN : TendstoUniformly (fun n (p : S3) => F n p) (fun p => N (R p)) atTop :=
    actual_uniform_continuous_coeff hR cs.continuous hAR
  let E₁ := E4 →L[ℝ] E4
  let L₁ (n : ℕ) (p : S3) : E₁ := fderiv ℝ N (A n p)
  let Q₁ (p : S3) : E₁ := fderiv ℝ N (R p)
  have str₁ := strong_infinity_of_uniform
    (fun n => cs₁.continuous.comp ((sA n).continuous.comp continuous_subtype_val))
    (cs₁.continuous.comp hR) (actual_uniform_continuous_coeff hR cs₁.continuous hAR)
  have fDer (i : Fin 3) := strong_native_bilin (ContinuousLinearMap.id ℝ E₁) (r:=4)
    str₁.1 (fun n => hG n i) str₁.2.1 (hD i) str₁.2.2 (hGstrong i)
  -- Evaluate the actual bilinear Hessian in the original four basis vectors
  -- first. Every coefficient now lies in the same first-level operator norm.
  -- The equality of the finite sum to the actual Hessian is proved below.
  let basis := S4StereographicMetric.basis
  let HessianBasis (k : Fin 4) (x : E4) : E₁ := fderiv ℝ (fderiv ℝ N) x (basis k)
  let stageH (k : Fin 4) (n : ℕ) (p : S3) := HessianBasis k (A n p)
  let limitH (k : Fin 4) (p : S3) := HessianBasis k (R p)
  have hHB (k : Fin 4) : Continuous (HessianBasis k) :=
    (cs₂.clm_apply contDiff_const).continuous
  have hH (k : Fin 4) := strong_infinity_of_uniform
    (fun n => (hHB k).comp ((sA n).continuous.comp continuous_subtype_val))
    ((hHB k).comp hR) (actual_uniform_continuous_coeff hR (hHB k) hAR)
  let coord (k : Fin 4) : E4 →L[ℝ] ℝ := EuclideanSpace.proj k
  have hCoord (k : Fin 4) (i : Fin 3) :=
    strong_native_clm (coord k) (fun n => hG n i) (hD i) (hGstrong i)
  let sm : E₁ →L[ℝ] ℝ →L[ℝ] E₁ := (ContinuousLinearMap.lsmul ℝ ℝ (E:=E₁)).flip
  let ht (i : Fin 3) (k : Fin 4) (n : ℕ) (p : S3) :=
    sm (stageH k n p) (coord k (G n i p))
  let h0t (i : Fin 3) (k : Fin 4) (p : S3) :=
    sm (limitH k p) (coord k (D i p))
  have hEach (i : Fin 3) (k : Fin 4) :
      (∀ n, MemLp (ht i k n) 4 μ) ∧ MemLp (h0t i k) 4 μ ∧ StrongNativeConvergence 4 (ht i k) (h0t i k) :=
    strong_native_bilin sm (r:=4) (hH k).1 (hCoord k i).1 (hH k).2.1 (hCoord k i).2.1
      (hH k).2.2 (hCoord k i).2.2
  have hsum (i : Fin 3) := strongNativeL4_actual_finite_sum (Finset.univ : Finset (Fin 4))
    (fun k _ => hEach i k)
  have rawHessianRead (x v : E4) :
      (∑ k : Fin 4, sm (HessianBasis k x) (coord k v)) = fderiv ℝ (fderiv ℝ N) x v := by
    change (∑ k : Fin 4, v k • fderiv ℝ (fderiv ℝ N) x (basis k)) = _
    simp_rw [← map_smul]
    rw [← map_sum]
    congr 1
    exact native_basis_reconstruct v
  have readH (i : Fin 3) (n : ℕ) :
      (fun p : S3 => ∑ k : Fin 4, ht i k n p) =
        (fun p : S3 => fderiv ℝ (fderiv ℝ N) (A n p) (G n i p)) :=
    funext fun p => rawHessianRead (A n p) (G n i p)
  have readH0 (i : Fin 3) :
      (fun p : S3 => ∑ k : Fin 4, h0t i k p) =
        (fun p : S3 => fderiv ℝ (fderiv ℝ N) (R p) (D i p)) :=
    funext fun p => rawHessianRead (R p) (D i p)
  have cDer (i : Fin 3) :
      (∀ n, MemLp (fun p : S3 => fderiv ℝ (fderiv ℝ N) (A n p) (G n i p)) 4 μ) ∧
      MemLp (fun p : S3 => fderiv ℝ (fderiv ℝ N) (R p) (D i p)) 4 μ ∧
      StrongNativeConvergence 4 (fun n (p : S3) => fderiv ℝ (fderiv ℝ N) (A n p) (G n i p))
        (fun p : S3 => fderiv ℝ (fderiv ℝ N) (R p) (D i p)) := by
    have readSeq :
        (fun n (p : S3) => ∑ k : Fin 4, ht i k n p) =
          (fun n (p : S3) => fderiv ℝ (fderiv ℝ N) (A n p) (G n i p)) :=
      funext (readH i)
    simpa only [readH,readH0,readSeq] using hsum i
  have vDer (i j : Fin 3) := strong_native_bilin (ContinuousLinearMap.id ℝ E₁) (r:=2)
    (cDer i).1 (fun n => hG n j) (cDer i).2.1 (hD j) (cDer i).2.2 (hGstrong j)
  have sDer (i j : Fin 3) := strong_native_bilin (ContinuousLinearMap.id ℝ E₁) (r:=2)
    str₁.1 (fun n => hLm n i j) str₁.2.1 (hQ i j) str₁.2.2 (hLstrong i j)
  have Cm n i j : MemLp (C n i j) 2 μ := ((vDer i j).1 n).add ((sDer i j).1 n)
  have qM i j : MemLp (actualNormalizeSecond R D Q i j) 2 μ :=
    (vDer i j).2.1.add (sDer i j).2.1
  have hCs i j : StrongNativeConvergence 2 (fun n => C n i j) (actualNormalizeSecond R D Q i j) :=
    StrongNativeConvergence.add (by norm_num) (vDer i j).2.2 (sDer i j).2.2
  have fM : MemLp (fun p : S3 => N (R p)) 2 μ := ContinuousMap.memLp μ ℝ
    (⟨_,cs.continuous.comp hR⟩ : C(S3,E4))
  have FM n : MemLp (fun p : S3 => F n p) 2 μ := ContinuousMap.memLp μ ℝ
    (⟨_,(sF n).continuous.comp continuous_subtype_val⟩ : C(S3,E4))
  have fLim : StrongNativeConvergence 2 (fun n (p : S3) => F n p) (fun p => N (R p)) := by
    exact_mod_cast actual_uniform_strong_native (k:=2) (by decide)
      (fun n => (sF n).continuous.comp continuous_subtype_val) (cs.continuous.comp hR) sN
  refine ⟨cs.continuous.comp hR,?_,fun i => (fDer i).2.1,qM,?_,?_⟩
  · intro p
    have hpos : (1/4 : ℝ) < ‖R p‖ := (by norm_num : (1/4 : ℝ) < 1/2).trans_le (h₀ p)
    change ‖smoothOriginalNormalization (R p)‖ = 1
    rw [smoothOriginalNormalization_is_original hpos]
    exact unitRadial_norm (norm_ne_zero_iff.mp (ne_of_gt ((by norm_num : (0:ℝ) < 1/2).trans_le (h₀ p))))
  · exact actual_weak_round_rows_closed_under_strong (by simp) (by simp) FM fM
      (fun n i => (fDer i).1 n) (fun i => (fDer i).2.1) fLim (fun i => (fDer i).2.2)
      (fun n => by
        change HasOriginalNativeGaugeRows (fun p => F n p) (fun i p => B n i p)
        simpa only [row₁] using smoothRoundAmbientIBP (F n) (sF n))
  · intro j
    exact actual_weak_round_rows_closed_under_strong (by simp) (by simp)
      ((fDer j).1) ((fDer j).2.1)
      (fun n i => Cm n i j) (fun i => qM i j) ((fDer j).2.2) (fun i => hCs i j)
      (fun n => by
        change HasOriginalNativeGaugeRows (fun p => B n j p) (fun i p => C n i j p)
        simpa only [row₂] using smoothRoundAmbientIBP (B n j) (sB n j))


#check (@KnotHolonomy.ProofExecution20261113.B2827OriginalNativeRoundQuaternionNormalization.the_same_native_round_quaternion_normalization_has_its_actual_two_weak_rows : ∀     (R : S3 → E4) (D : Fin 3 → S3 → E4) (Q : Fin 3 → Fin 3 → S3 → E4)
    (hR : Continuous R) (h₀ : ∀ p, (1/2 : ℝ) ≤ ‖R p‖)
    (hD : ∀ i, MemLp (D i) 4 μ) (hQ : ∀ i j, MemLp (Q i j) 2 μ)
    (w1 : HasOriginalNativeGaugeRows R D)
    (w2 : ∀ j, HasOriginalNativeGaugeRows (D j) (fun i => Q i j)),
    let f := fun p => KnotHolonomy.ProofExecution20261113.B2827OriginalNativeRoundQuaternionNormalization.smoothOriginalNormalization (R p)
    let d := KnotHolonomy.ProofExecution20261113.B2827OriginalNativeRoundQuaternionNormalization.actualNormalizeFirst R D
    let q := KnotHolonomy.ProofExecution20261113.B2827OriginalNativeRoundQuaternionNormalization.actualNormalizeSecond R D Q
    Continuous f ∧ (∀ p, ‖f p‖ = 1) ∧ (∀ i, MemLp (d i) 4 μ) ∧
      (∀ i j, MemLp (q i j) 2 μ) ∧ HasOriginalNativeGaugeRows f d ∧
      (∀ j, HasOriginalNativeGaugeRows (d j) (fun i => q i j)))


open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``Classical.choice, ``Quot.sound, ``propext]
  unless !(← getOptions).getBool `debug.skipKernelTC false do throwError "B2827 A kernel inactive"
  let locals := env.constants.map₂.toList.map (·.2)
  for c in locals do
    unless (env.getModuleIdxFor? c.name).isNone && !c.isUnsafe && !c.isPartial && !c.isAxiom &&
        !c.type.hasSorry && !c.type.hasMVar do throwError "B2827 A invalid local declaration {c.name}"
    match c.value? (allowOpaque := true) with
    | some v =>
      unless !v.hasSorry && !v.hasMVar do throwError "B2827 A invalid proof {c.name}"
    | none =>
      match c with
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "B2827 A missing local proof/data {c.name}"
    let ax ← collectAxioms c.name
    unless ax.all allowed.contains do throwError "B2827 A nonstandard axiom {c.name}: {ax}"
    logInfo m!"B2827_A_CURRENT_DECL {c.name} axioms={ax}"
  let m2767 := `KnotHolonomy.ProofExecution20261113.OriginalNativeWeakSphereGaugeCubicReadsItsActualIntegralDegree
  let m2754 := `KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereWeakCoulombHasItsActualPolynomialApproximation
  let m2745 := `KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity
  let rows : Array (TSyntax `term × TSyntax `term × Name × Nat) := #[
    (← `(term| @actualHaarKernel_pointwise_power), ← `(term| @normalizedKernel_row_mass), m2754,1),
    (← `(term| @actualHaarKernel_pointwise_power), ← `(term| @normWeight_integrable), m2754,2),
    (← `(term| @actualOriginalHaar_is_contractive_in_H2_and_jetL4), ← `(term| @normalizedKernel_column_mass), m2754,1),
    (← `(term| @actualOriginalHaar_is_contractive_in_H2_and_jetL4), ← `(term| @weighted_product_integrable), m2754,1),
    (← `(term| @actualOriginalHaar_strong_H2_and_jetL4), ← `(term| @averageOnNativeSphere_uniform), m2767,1),
    (← `(term| @actualOriginalHaar_strong_H2_and_jetL4), ← `(term| @averageOnNativeSphere_sub), m2767,1),
    (← `(term| @smoothRoundAmbientIBP), ← `(term| @Xd_integral_zero), m2745,1),
    (← `(term| @actual_strong_native_integral_test), ← `(term| @StrongNativeConvergence.lower), m2767,1),
    (← `(term| @actual_strong_native_integral_test), ← `(term| @strong_native_bilin), m2767,1),
    (← `(term| @the_same_native_round_quaternion_normalization_has_its_actual_two_weak_rows),
      ← `(term| @ambientPolynomial_has_exact_gauge_rows), m2767,2),
    (← `(term| @the_same_native_round_quaternion_normalization_has_its_actual_two_weak_rows),
      ← `(term| @strong_native_bilin), m2767,4),
    (← `(term| @the_same_native_round_quaternion_normalization_has_its_actual_two_weak_rows),
      ← `(term| @strong_native_clm), m2767,1),
    (← `(term| @the_same_native_round_quaternion_normalization_has_its_actual_two_weak_rows),
      ← `(term| @native_basis_reconstruct), m2767,1)]
  for (srcTerm,donorTerm,mod,wanted) in rows do
    let e ← Elab.Command.liftTermElabM (Elab.Term.elabTerm srcTerm none)
    let de ← Elab.Command.liftTermElabM (Elab.Term.elabTerm donorTerm none)
    let se := e.getAppFn.constName!
    let donor := de.getAppFn.constName!
    let some sc := env.find? se | throwError "B2827 A missing receiver {se}"
    let some dc := env.find? donor | throwError "B2827 A missing original head {donor}"
    let some idx := env.getModuleIdxFor? donor | throwError "B2827 A parent is not imported {donor}"
    let origin := env.header.moduleNames[idx]!
    unless origin == mod do throwError "B2827 A wrong original object {donor}: {origin}"
    let declared ← Elab.Command.liftTermElabM <| Meta.forallTelescope dc.type fun args _ => pure args.size
    let reduced ← Elab.Command.liftTermElabM <| Meta.forallTelescopeReducing dc.type fun args _ => pure args.size
    let some body := sc.value? (allowOpaque := true) | throwError "B2827 A no actual proof body {se}"
    let seen ← IO.mkRef (#[] : Array Nat)
    let scan (x : Expr) : BaseIO Unit := x.forEach fun t => do
      if t.getAppFn.isConstOf donor then seen.modify (·.push t.getAppNumArgs')
    liftM (scan body)
    let observations ← seen.get
    let exactHits := (observations.filter (· == declared)).size
    unless exactHits ≥ wanted do
      logError m!"B2827_A_MISSING_DECLARED_SATURATED_NATIVE_CALL {se} -> {donor} @ {declared}; reduced={reduced}; want≥{wanted}; observed={observations}"
    logInfo m!"B2827_A_ACTUAL_CALL {se} -> {donor} declared={declared} reduced={reduced} count={exactHits} origin={origin} typeOnly=false"
  logInfo m!"B2827_A_CURRENT_COUNT {locals.length}"
  logInfo "B2827_A_EXACT_NATIVE_HAAR_ORDERED_H2_STD3"

end KnotHolonomy.ProofExecution20261113.B2827OriginalNativeRoundQuaternionNormalization
