import KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004CompactLowFrequency
import KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004HighFrequencyCutoff

/-! E25 on the weighted representative produced by negative-order duality.
The input below is z_s = w_s Fourier(D), which belongs to the actual original
real spectrum even when the distribution D does not belong to bare L2. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
open Set Filter MeasureTheory
open scoped ENNReal Topology FourierTransform
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier NativeIntegerFourierJets
open KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004CompactLowFrequency
namespace P038.WeightedLowFrequency
private abbrev X (d : ℕ) := NativeE d
private abbrev V (r : ℕ) := ComplexCoefficient r
private abbrev vol (d : ℕ) : Measure (X d) := volume
private abbrev CV (d r : ℕ) := Lp (V r) 2 (vol d)
private abbrev Spec (d r : ℕ) := ↥(realSpectrum d r)

def weight {d : ℕ} (s : ℤ) (ξ : X d) : ℝ := (Real.sqrt (1+‖ξ‖^2))^s

theorem radius_pos {d : ℕ} (ξ : X d) : 0 < Real.sqrt (1+‖ξ‖^2) :=
  Real.sqrt_pos.mpr (by positivity)

theorem weight_even {d : ℕ} (s : ℤ) (ξ : X d) : weight s (-ξ) = weight s ξ := by
  simp only [weight,norm_neg]

theorem inverse_next_weight {d : ℕ} (s : ℤ) (ξ : X d) :
    weight (-(s+1)) ξ * weight 1 ξ = weight (-s) ξ := by
  unfold weight
  rw [← zpow_add₀ (radius_pos ξ).ne']
  congr 1
  omega

theorem reflected_ae (d r : ℕ) (z : CV d r) :
    (fun ξ : X d => reflectionL2 d r z ξ) =ᵐ[vol d] (fun ξ : X d => z (-ξ)) := by
  have hz := Lp.coeFn_compMeasurePreserving z (modelReflection d).measurePreserving
  exact hz

theorem conjugated_ae (d r : ℕ) (z : CV d r) :
    (fun ξ : X d => coefficientConjugateL2 d r z ξ) =ᵐ[vol d]
      (fun ξ : X d => coefficientConjugate r (z ξ)) := by
  filter_upwards [coefficientConjugateL2_ae d r z] with ξ hξ
  apply PiLp.ext
  intro j
  change coefficientConjugateL2 d r z ξ j = coefficientConjugate r (z ξ) j
  rw [coefficientConjugate_apply]
  exact hξ j

theorem reflected_conjugate_ae (d r : ℕ) (z : CV d r) :
    (fun ξ : X d => coefficientConjugateL2 d r (reflectionL2 d r z) ξ) =ᵐ[vol d]
      (fun ξ : X d => coefficientConjugate r (z (-ξ))) := by
  filter_upwards [conjugated_ae d r (reflectionL2 d r z), reflected_ae d r z] with ξ hC hR
  exact hC.trans (congrArg (coefficientConjugate r) hR)

theorem spectrum_symmetry_ae (d r : ℕ) (z : Spec d r) :
    (fun ξ : X d => coefficientConjugate r (z.val (-ξ))) =ᵐ[vol d] (fun ξ : X d => z.val ξ) := by
  have h : coefficientConjugateL2 d r (reflectionL2 d r z.val) = z.val := z.property
  filter_upwards [reflected_conjugate_ae d r z.val] with ξ hξ
  exact hξ.symm.trans (congrArg (fun u : CV d r => u ξ) h)

theorem product_mem_actual_spectrum (d r : ℕ) (b : X d → ℝ)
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

/-- The actual original low-frequency operator receives z_s at order zero.
The returned spectrum is the order-(s+1) representative, with the same real
distribution amplitude and a literal unweighted output when s=-1. -/
theorem original_weighted_representative_gain
    (d r : ℕ) (rCut : NativeE d → ℝ) (R B : ℝ)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hMeas : Measurable rCut)
    (hEven : ∀ ξ, rCut (-ξ) = rCut ξ)
    (hOutside : ∀ ξ, R < ‖ξ‖ → rCut ξ = 1)
    (hMagnitude : ∀ ξ, |1-rCut ξ| ≤ B) :
    ∃ C : realSpectrum d r →L[ℝ] realSpectrum d r,
      (∀ z : realSpectrum d r,
        (fun ξ => (C z).val ξ) =ᵐ[volume] (fun ξ => (1-rCut ξ) • z.val ξ)) ∧
      ∀ (s : ℤ) (z_s : realSpectrum d r),
        ∃ z_next : realSpectrum d r,
          ‖z_next‖ ≤ (B * Real.sqrt (1+R^2)) * ‖z_s‖ ∧
          (fun ξ => z_next.val ξ) =ᵐ[volume]
            (fun ξ => weight 1 ξ • (C z_s).val ξ) ∧
          (fun ξ => weight (-(s+1)) ξ • z_next.val ξ) =ᵐ[volume]
            (fun ξ => (1-rCut ξ) • (weight (-s) ξ • z_s.val ξ)) ∧
          (s = -1 → (fun ξ => z_next.val ξ) =ᵐ[volume]
            (fun ξ => (1-rCut ξ) • (weight 1 ξ • z_s.val ξ))) := by
  classical
  obtain ⟨C,A,hC,hA,hread,hsupp,hFourier,hgain⟩ :=
    originalP004RealSpectrum_compactLowFrequency_oneOrder d r rCut R B
      hR hB hMeas hEven hOutside hMagnitude
  refine ⟨C,hread,?_⟩
  intro s z_s
  have hz0 : MemLp (fun ξ : X d => weight 0 ξ • z_s.val ξ) 2 (vol d) := by
    simpa only [weight,zpow_zero,one_smul] using Lp.memLp z_s.val
  obtain ⟨hnext,hbound⟩ := hgain 0 z_s hz0
  have hnext' : MemLp (fun ξ : X d => weight 1 ξ • (C z_s).val ξ) 2 (vol d) := hnext
  let z_next : realSpectrum d r :=
    ⟨hnext'.toLp (fun ξ => weight 1 ξ • (C z_s).val ξ),
      product_mem_actual_spectrum d r (weight 1) (weight_even 1) (C z_s) hnext'⟩
  have hnext_read : (fun ξ : X d => z_next.val ξ) =ᵐ[volume]
      (fun ξ => weight 1 ξ • (C z_s).val ξ) := hnext'.coeFn_toLp
  have hzLp : hz0.toLp (fun ξ => weight 0 ξ • z_s.val ξ) = z_s.val := by
    apply Lp.ext
    filter_upwards [hz0.coeFn_toLp] with ξ hξ
    simpa only [weight,zpow_zero,one_smul] using hξ
  refine ⟨z_next,?_,hnext_read,?_,?_⟩
  · change ‖hnext'.toLp _‖ ≤ _
    change ‖hnext'.toLp (fun ξ => weight 1 ξ • (C z_s).val ξ)‖ ≤
      (B * Real.sqrt (1+R^2)) * ‖hz0.toLp (fun ξ => weight 0 ξ • z_s.val ξ)‖ at hbound
    rw [hzLp] at hbound
    exact hbound
  · filter_upwards [hnext_read,hread z_s] with ξ hn hc
    rw [hn,hc,smul_smul,smul_smul,smul_smul]
    congr 1
    rw [inverse_next_weight,mul_comm]
  · intro hs
    filter_upwards [hnext_read,hread z_s] with ξ hn hc
    rw [hn,hc,smul_comm]

end P038.WeightedLowFrequency

