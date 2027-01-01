import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E08RealSpectrum
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E10Bounds

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped ENNReal Topology FourierTransform
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier NativeIntegerFourierJets

namespace KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004CompactLowFrequency


set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000



private abbrev X (d : ℕ) := NativeE d
private abbrev V (r : ℕ) := ComplexCoefficient r
private abbrev vol (d : ℕ) : Measure (X d) := volume
private abbrev CV (d r : ℕ) := Lp (V r) 2 (vol d)
private abbrev Spec (d r : ℕ) := ↥(realSpectrum d r)
private def radiusWeight {d : ℕ} (ξ : X d) : ℝ := Real.sqrt (1 + ‖ξ‖^2)
private def integerWeight {d : ℕ} (s : ℤ) (ξ : X d) : ℝ := (radiusWeight ξ)^s

private theorem radiusWeight_pos {d : ℕ} (ξ : X d) : 0 < radiusWeight ξ := by
  unfold radiusWeight
  exact Real.sqrt_pos.2 (by positivity)

private theorem integerWeight_measurable {d : ℕ} (s : ℤ) :
    Measurable (fun ξ : X d => integerWeight s ξ) := by
  have h : Continuous (fun ξ : X d => radiusWeight ξ) := by
    unfold radiusWeight
    exact Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))
  unfold integerWeight
  exact (h.zpow₀ s (fun ξ => Or.inl (ne_of_gt (radiusWeight_pos ξ)))).measurable

private theorem integerWeight_succ {d : ℕ} (s : ℤ) (ξ : X d) :
    integerWeight (s+1) ξ = integerWeight s ξ * radiusWeight ξ := by
  unfold integerWeight
  rw [zpow_add₀ (ne_of_gt (radiusWeight_pos ξ)), zpow_one]

private theorem integerWeight_nat_sq {d : ℕ} (m : ℕ) (ξ : X d) :
    (integerWeight (m : ℤ) ξ)^2 = (1 + ‖ξ‖^2)^m := by
  unfold integerWeight
  rw [zpow_natCast]
  calc
    ((radiusWeight ξ)^m)^2 = ((radiusWeight ξ)^2)^m := by
      rw [←pow_mul, ←pow_mul, Nat.mul_comm m 2]
    _ = (1 + ‖ξ‖^2)^m := by
      unfold radiusWeight
      rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖ξ‖^2)]

theorem originalP004CoreBesselEnergy_eq_signedWeight
    (d r m : ℕ) (f : SchwartzMap (NativeE d) (NativeE r)) :
    besselCoreNormSq d r m f =
      ∫ ξ : NativeE d,
        ‖((Real.sqrt (1 + ‖ξ‖^2)) ^ (m : ℤ)) •
          FourierTransform.fourier (complexifySchwartz d r f) ξ‖^2 := by
  unfold besselCoreNormSq
  apply integral_congr_ae
  refine ae_of_all _ (fun ξ => ?_)
  let g := FourierTransform.fourier (complexifySchwartz d r f) ξ
  change (1 + ‖ξ‖^2)^m * ‖g‖^2 = ‖integerWeight (m : ℤ) ξ • g‖^2
  have hp : 0 ≤ integerWeight (m : ℤ) ξ :=
    zpow_nonneg (radiusWeight_pos ξ).le _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp, mul_pow, integerWeight_nat_sq]


private theorem product_memLp_of_bounded {d r : ℕ} (b : X d → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hm : Measurable b) (hb : ∀ x, |b x| ≤ B) (z : CV d r) :
    MemLp (fun x => b x • z x) 2 (vol d) := by
  let hz : MemLp (fun x : X d => z x) 2 (vol d) := Lp.memLp z
  have hbm : AEStronglyMeasurable b (vol d) := hm.aestronglyMeasurable
  have hdom : ∀ᵐ x ∂(vol d), ‖b x • z x‖ ≤ ‖(B • (fun y : X d => z y)) x‖ := by
    refine ae_of_all _ (fun x => ?_)
    change ‖b x • z x‖ ≤ ‖B • z x‖
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  exact (hz.const_smul B).mono (hbm.smul hz.aestronglyMeasurable) hdom

private theorem reflected_ae (d r : ℕ) (z : CV d r) :
    (fun ξ : X d => reflectionL2 d r z ξ) =ᵐ[vol d] (fun ξ : X d => z (-ξ)) := by
  have hz := Lp.coeFn_compMeasurePreserving z (modelReflection d).measurePreserving
  exact hz

private theorem conjugated_ae (d r : ℕ) (z : CV d r) :
    (fun ξ : X d => coefficientConjugateL2 d r z ξ) =ᵐ[vol d]
      (fun ξ : X d => coefficientConjugate r (z ξ)) := by
  filter_upwards [coefficientConjugateL2_ae d r z] with ξ hξ
  apply PiLp.ext
  intro j
  change coefficientConjugateL2 d r z ξ j = coefficientConjugate r (z ξ) j
  rw [coefficientConjugate_apply]
  exact hξ j

private theorem reflected_conjugate_ae (d r : ℕ) (z : CV d r) :
    (fun ξ : X d => coefficientConjugateL2 d r (reflectionL2 d r z) ξ) =ᵐ[vol d]
      (fun ξ : X d => coefficientConjugate r (z (-ξ))) := by
  filter_upwards [conjugated_ae d r (reflectionL2 d r z), reflected_ae d r z] with ξ hC hR
  exact hC.trans (congrArg (coefficientConjugate r) hR)

private theorem spectrum_symmetry_ae (d r : ℕ) (z : Spec d r) :
    (fun ξ : X d => coefficientConjugate r (z.val (-ξ))) =ᵐ[vol d] (fun ξ : X d => z.val ξ) := by
  have h : coefficientConjugateL2 d r (reflectionL2 d r z.val) = z.val := z.property
  filter_upwards [reflected_conjugate_ae d r z.val] with ξ hξ
  exact hξ.symm.trans (congrArg (fun u : CV d r => u ξ) h)

private theorem product_mem_actual_spectrum (d r : ℕ) (b : X d → ℝ)
    (heven : ∀ ξ : X d, b (-ξ) = b ξ)
    (z : Spec d r) (hb : MemLp (fun ξ : X d => b ξ • z.val ξ) 2 (vol d)) :
    hb.toLp (fun ξ : X d => b ξ • z.val ξ) ∈ realSpectrum d r := by
  let g : CV d r := hb.toLp (fun ξ : X d => b ξ • z.val ξ)
  have hg : (fun ξ : X d => g ξ) =ᵐ[vol d] (fun ξ : X d => b ξ • z.val ξ) := hb.coeFn_toLp
  have hneg := (modelReflection d).measurePreserving.quasiMeasurePreserving.ae_eq_comp hg
  change coefficientConjugateL2 d r (reflectionL2 d r g) = g
  apply Lp.ext
  filter_upwards [reflected_conjugate_ae d r g, hneg, hg, spectrum_symmetry_ae d r z] with ξ hC hNeg hG hZ
  change g (-ξ) = b (-ξ) • z.val (-ξ) at hNeg
  calc
    _ = coefficientConjugate r (g (-ξ)) := hC
    _ = coefficientConjugate r (b (-ξ) • z.val (-ξ)) := congrArg (coefficientConjugate r) hNeg
    _ = b (-ξ) • coefficientConjugate r (z.val (-ξ)) := (coefficientConjugate r).map_smul _ _
    _ = g ξ := by rw [heven, hZ, hG]


private theorem boundedRealMultiplication (d r : ℕ) (b : X d → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hm : Measurable b) (hb : ∀ ξ, |b ξ| ≤ B)
    (heven : ∀ ξ, b (-ξ) = b ξ) :
    ∃ C : Spec d r →L[ℝ] Spec d r,
      ‖C‖ ≤ B ∧ ∀ z : Spec d r,
        (fun ξ : X d => (C z).val ξ) =ᵐ[vol d] (fun ξ : X d => b ξ • z.val ξ) := by
  let H (z : Spec d r) : MemLp (fun ξ : X d => b ξ • z.val ξ) 2 (vol d) :=
    product_memLp_of_bounded b B hB hm hb z.val
  let G (z : Spec d r) : CV d r := (H z).toLp (fun ξ => b ξ • z.val ξ)
  have hG (z : Spec d r) : (fun ξ : X d => G z ξ) =ᵐ[vol d] (fun ξ : X d => b ξ • z.val ξ) :=
    (H z).coeFn_toLp
  let L : Spec d r →ₗ[ℝ] Spec d r :=
    { toFun z := ⟨G z, product_mem_actual_spectrum d r b heven z (H z)⟩
      map_add' := by
        intro z t
        apply Subtype.ext
        change G (z+t) = G z + G t
        apply Lp.ext
        filter_upwards [hG (z+t), hG z, hG t, Lp.coeFn_add z.val t.val, Lp.coeFn_add (G z) (G t)]
          with ξ haz hz ht hin hout
        change G (z+t) ξ = (G z + G t) ξ
        calc
          _ = b ξ • ((z.val + t.val) ξ) := haz
          _ = b ξ • (z.val ξ + t.val ξ) := congrArg (fun u : V r => b ξ • u) hin
          _ = G z ξ + G t ξ := by
            rw [smul_add]
            exact (congrArg₂ (fun a b : V r => a + b) hz ht).symm
          _ = _ := hout.symm
      map_smul' := by
        intro c z
        apply Subtype.ext
        change G (c • z) = c • G z
        apply Lp.ext
        filter_upwards [hG (c • z), hG z, Lp.coeFn_smul c z.val, Lp.coeFn_smul c (G z)]
          with ξ hcz hz hin hout
        change G (c • z) ξ = (c • G z) ξ
        calc
          _ = b ξ • ((c • z.val) ξ) := hcz
          _ = b ξ • (c • z.val ξ) := congrArg (fun u : V r => b ξ • u) hin
          _ = c • (b ξ • z.val ξ) := smul_comm _ _ _
          _ = c • G z ξ := (congrArg (fun a : V r => c • a) hz).symm
          _ = _ := hout.symm }
  have hbnd (z : Spec d r) : ‖L z‖ ≤ B * ‖z‖ := by
    change ‖G z‖ ≤ B * ‖z.val‖
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hG z] with ξ hξ
    rw [hξ, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _)
  let C := L.mkContinuous B hbnd
  have hC : ‖C‖ ≤ B := C.opNorm_le_bound hB hbnd
  exact ⟨C, hC, hG⟩


private theorem weighted_support_pointwise {d r : ℕ} (s : ℤ)
    (R B : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B) (b : X d → ℝ)
    (hb : ∀ ξ, |b ξ| ≤ B) (hOutside : ∀ ξ : X d, R < ‖ξ‖ → b ξ = 0)
    (ξ : X d) (z : V r) :
    ‖integerWeight (s+1) ξ • (b ξ • z)‖ ≤
      (B * Real.sqrt (1 + R^2)) * ‖integerWeight s ξ • z‖ := by
  by_cases hξ : R < ‖ξ‖
  · rw [hOutside ξ hξ, zero_smul, smul_zero, norm_zero]
    positivity
  · have hnorm : ‖ξ‖ ≤ R := le_of_not_gt hξ
    have hsq : ‖ξ‖^2 ≤ R^2 := by
      calc
        ‖ξ‖^2 = ‖ξ‖ * ‖ξ‖ := pow_two _
        _ ≤ R * R := mul_le_mul hnorm hnorm (norm_nonneg _) hR
        _ = R^2 := (pow_two _).symm
    have hr : radiusWeight ξ ≤ Real.sqrt (1 + R^2) := by
      unfold radiusWeight
      exact Real.sqrt_le_sqrt (by linarith)
    rw [integerWeight_succ]
    have hscalar : (integerWeight s ξ * radiusWeight ξ) • (b ξ • z) =
        (radiusWeight ξ * b ξ) • (integerWeight s ξ • z) := by
      simp only [smul_smul]
      congr 1
      ring
    rw [hscalar, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (radiusWeight_pos ξ).le]
    exact mul_le_mul_of_nonneg_right
      (calc
        radiusWeight ξ * |b ξ| ≤ Real.sqrt (1+R^2) * B :=
          mul_le_mul hr (hb ξ) (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = B * Real.sqrt (1+R^2) := mul_comm _ _)
      (norm_nonneg _)

private theorem memLp_weightedComparison {d r : ℕ} (u v : X d → V r) (M : ℝ)
    (hM : 0 ≤ M) (hv : MemLp v 2 (vol d)) (hm : AEStronglyMeasurable u (vol d))
    (h : ∀ᵐ ξ ∂(vol d), ‖u ξ‖ ≤ M * ‖v ξ‖) :
    ∃ hu : MemLp u 2 (vol d), ‖hu.toLp u‖ ≤ M * ‖hv.toLp v‖ := by
  have hdom : ∀ᵐ ξ ∂(vol d), ‖u ξ‖ ≤ ‖(M • v) ξ‖ := by
    filter_upwards [h] with ξ hξ
    change ‖u ξ‖ ≤ ‖M • v ξ‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hM]
    exact hξ
  let hu : MemLp u 2 (vol d) := (hv.const_smul M).mono hm hdom
  refine ⟨hu, Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp, h] with ξ huξ hvξ hξ
  rw [huξ, hvξ]
  exact hξ


theorem originalP004RealSpectrum_compactLowFrequency_oneOrder
    (d r : ℕ) (rCut : NativeE d → ℝ) (R B : ℝ)
    (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hMeas : Measurable rCut)
    (hEven : ∀ ξ : NativeE d, rCut (-ξ) = rCut ξ)
    (hOutside : ∀ ξ : NativeE d, R < ‖ξ‖ → rCut ξ = 1)
    (hMagnitude : ∀ ξ : NativeE d, |1 - rCut ξ| ≤ B) :
    let μ : Measure (NativeE d) := volume
    let F := realSpectrumFourier d r
    let w (s : ℤ) (ξ : NativeE d) : ℝ := (Real.sqrt (1 + ‖ξ‖^2)) ^ s
    ∃ C : realSpectrum d r →L[ℝ] realSpectrum d r,
      ∃ A : ChartL2 d r →L[ℝ] ChartL2 d r,
        ‖C‖ ≤ B ∧ ‖A‖ ≤ B ∧
        (∀ z : realSpectrum d r,
          (fun ξ : NativeE d => (C z).val ξ) =ᵐ[μ]
            (fun ξ : NativeE d => (1 - rCut ξ) • z.val ξ)) ∧
        (∀ z : realSpectrum d r, ∀ᵐ ξ ∂μ, R < ‖ξ‖ → (C z).val ξ = 0) ∧
        (∀ u : ChartL2 d r, F (A u) = C (F u)) ∧
        (∀ (s : ℤ) (z : realSpectrum d r)
            (hz : MemLp (fun ξ : NativeE d => w s ξ • z.val ξ) 2 μ),
          ∃ hnext : MemLp (fun ξ : NativeE d => w (s+1) ξ • (C z).val ξ) 2 μ,
            ‖hnext.toLp (fun ξ : NativeE d => w (s+1) ξ • (C z).val ξ)‖ ≤
              (B * Real.sqrt (1 + R^2)) * ‖hz.toLp (fun ξ : NativeE d => w s ξ • z.val ξ)‖) := by
  classical
  intro μ F w
  let b (ξ : X d) : ℝ := 1 - rCut ξ
  have hbm : Measurable b := measurable_const.sub hMeas
  have hbeven (ξ : X d) : b (-ξ) = b ξ := congrArg (fun y : ℝ => 1-y) (hEven ξ)
  have hbsupp (ξ : X d) (hξ : R < ‖ξ‖) : b ξ = 0 := by
    change 1 - rCut ξ = 0
    rw [hOutside ξ hξ, sub_self]
  obtain ⟨C,hC,hCread⟩ := boundedRealMultiplication d r b B hB hbm hMagnitude hbeven
  let A : ChartL2 d r →L[ℝ] ChartL2 d r :=
    F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (C.comp F.toContinuousLinearEquiv.toContinuousLinearMap)
  have hActual (u : ChartL2 d r) : F (A u) = C (F u) := by
    change F (F.symm (C (F u))) = C (F u)
    exact F.apply_symm_apply _
  have hA : ‖A‖ ≤ B := by
    apply A.opNorm_le_bound hB
    intro u
    calc
      ‖A u‖ = ‖F (A u)‖ := (F.norm_map _).symm
      _ = ‖C (F u)‖ := congrArg norm (hActual u)
      _ ≤ ‖C‖ * ‖F u‖ := C.le_opNorm _
      _ ≤ B * ‖F u‖ := mul_le_mul_of_nonneg_right hC (norm_nonneg _)
      _ = B * ‖u‖ := congrArg (fun v : ℝ => B*v) (F.norm_map u)
  have hsupp (z : Spec d r) : ∀ᵐ ξ ∂μ, R < ‖ξ‖ → (C z).val ξ = 0 := by
    filter_upwards [hCread z] with ξ hξ hRξ
    rw [hξ,hbsupp _ hRξ,zero_smul]
  refine ⟨C,A,hC,hA,hCread,hsupp,hActual,?_⟩
  intro s z hz
  let v (ξ : X d) : V r := integerWeight s ξ • z.val ξ
  let u (ξ : X d) : V r := integerWeight (s+1) ξ • (C z).val ξ
  have ha : AEStronglyMeasurable (fun ξ : X d => integerWeight (s+1) ξ) μ :=
    (integerWeight_measurable (d := d) (s+1)).aestronglyMeasurable
  have hu : AEStronglyMeasurable u μ := ha.smul (Lp.memLp (C z).val).aestronglyMeasurable
  have hbd : ∀ᵐ ξ ∂μ, ‖u ξ‖ ≤ (B * Real.sqrt (1+R^2)) * ‖v ξ‖ := by
    filter_upwards [hCread z] with ξ hξ
    change ‖integerWeight (s+1) ξ • (C z).val ξ‖ ≤
      (B * Real.sqrt (1+R^2)) * ‖integerWeight s ξ • z.val ξ‖
    rw [hξ]
    exact weighted_support_pointwise s R B hR hB b hMagnitude hbsupp ξ (z.val ξ)
  have hp : 0 ≤ B * Real.sqrt (1+R^2) := mul_nonneg hB (Real.sqrt_nonneg _)
  exact memLp_weightedComparison u v (B * Real.sqrt (1+R^2)) hp hz hu hbd


set_option pp.universes true
set_option pp.fullNames true
#check realSpectrumFourier
#check fourier_conjugate_reflection_L2
#check besselCoreNormSq
#check originalP004CoreBesselEnergy_eq_signedWeight
#check originalP004RealSpectrum_compactLowFrequency_oneOrder
#print axioms realSpectrumFourier
#print axioms fourier_conjugate_reflection_L2
#print axioms besselCoreNormSq
#print axioms originalP004CoreBesselEnergy_eq_signedWeight
#print axioms originalP004RealSpectrum_compactLowFrequency_oneOrder

end KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004CompactLowFrequency
