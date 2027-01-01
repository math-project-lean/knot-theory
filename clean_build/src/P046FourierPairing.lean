import P046OriginalOp

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open MeasureTheory Filter Set FourierTransform
open scoped ENNReal Topology InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier
open P038.FourierWeightedReal P038.SignedFourier

namespace P046.SymbolOperator

def modulated {d r t : ℕ} (a : Symbol d r t) (η : NativeE d)
    (v : ComplexCoefficient r) (x : NativeE d) : ComplexCoefficient t :=
  Composition.phase x η • a x η v

theorem modulated_integrable {d r t : ℕ} (a : Symbol d r t)
    (ha : ∀ η, Integrable (fun x => a x η) volume)
    (η : NativeE d) (v : ComplexCoefficient r) : Integrable (modulated a η v) := by
  have hi : Integrable (fun x => a x η v) :=
    (ContinuousLinearMap.apply ℂ (ComplexCoefficient t) v).integrable_comp (ha η)
  apply hi.norm.mono'
  · have hp : Continuous (fun x : NativeE d => Composition.phase x η) := by
      unfold Composition.phase
      fun_prop
    exact hp.aestronglyMeasurable.smul hi.aestronglyMeasurable
  · exact Eventually.of_forall fun x => by
      simp only [modulated, norm_smul, Composition.phase_norm, one_mul, le_refl]

theorem modulated_fourier {d r t : ℕ} (a : Symbol d r t)
    (ha : ∀ η, Integrable (fun x => a x η) volume)
    (ξ η : NativeE d) (v : ComplexCoefficient r) :
    𝓕 (modulated a η v) ξ = spatialKernel a ξ η v := by
  rw [spatialKernel, FourierReality.complex_fourier_apply d r t _ (ha η)]
  rw [Real.fourier_eq', Real.fourier_eq']
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only [modulated]
  rw [Composition.phase_readback, smul_smul, ← Complex.exp_add]
  congr 2
  rw [inner_sub_right]
  push_cast
  ring

/-- Mixed Plancherel for the compact spatial symbol times its positive phase.
Only the real original test in the other slot is Schwartz; the symbol is not
silently promoted to a Schwartz function or given infinite derivative bounds. -/
theorem symbol_test_pairing {d r t : ℕ} (a : Symbol d r t)
    (ha : ∀ η, Integrable (fun x => a x η) volume)
    (g : SignedTests.Test d t) (η : NativeE d) (v : ComplexCoefficient r) :
    (∫ ξ, inner ℂ (spatialKernel a ξ η v) (testFourier d t g ξ)) =
      ∫ x, inner ℂ (modulated a η v x) (complexTest d t g x) := by
  have hflip : (innerₗ (NativeE d)).flip = innerₗ (NativeE d) := by
    ext x y
    change inner ℝ y x = inner ℝ x y
    exact real_inner_comm x y
  have h := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
    (innerSL ℂ : ComplexCoefficient t →L⋆[ℂ] ComplexCoefficient t →L[ℂ] ℂ)
    (μ := (volume : Measure (NativeE d))) (ν := (volume : Measure (NativeE d)))
    (L := innerₗ (NativeE d)) Real.continuous_fourierChar continuous_inner
    (modulated_integrable a ha η v) (testFourier d t g).integrable
  rw [hflip] at h
  change (∫ ξ, inner ℂ (𝓕 (modulated a η v) ξ) (testFourier d t g ξ)) =
    ∫ x, inner ℂ (modulated a η v x)
      (𝓕⁻ (testFourier d t g : NativeE d → ComplexCoefficient t) x) at h
  simpa only [modulated_fourier a ha, ← SchwartzMap.fourierInv_coe,
    testFourier, FourierTransform.fourierInv_fourier_eq] using h

theorem integral_inner_left {d t : ℕ} (v : NativeE d → ComplexCoefficient t)
    (hv : Integrable v) (w : ComplexCoefficient t) :
    (∫ x, inner ℂ (v x) w) = inner ℂ (∫ x, v x) w := by
  calc
    _ = ∫ x, star (inner ℂ w (v x)) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => (inner_conj_symm (v x) w).symm
    _ = star (∫ x, inner ℂ w (v x)) := integral_conj
    _ = star (inner ℂ w (∫ x, v x)) := congrArg star (integral_inner hv w)
    _ = _ := inner_conj_symm _ _

theorem bounded_kernel_input_integrable {d r t : ℕ}
    (K : Symbol d r t)
    (hK : Continuous (fun p : NativeE d × NativeE d => K p.1 p.2))
    (D : ℝ) (hbound : ∀ ξ η, ‖K ξ η‖ ≤ D)
    (f : SchwartzMap (NativeE d) (ComplexCoefficient r)) (ξ : NativeE d) :
    Integrable (fun η => K ξ η (f η)) := by
  apply (f.integrable.norm.const_mul D).mono'
  · exact ((hK.comp (continuous_const.prodMk continuous_id)).clm_apply
      f.continuous).aestronglyMeasurable
  · exact Eventually.of_forall fun η =>
      ((K ξ η).le_opNorm (f η)).trans
        (mul_le_mul_of_nonneg_right (hbound ξ η) (norm_nonneg _))

theorem bounded_physical_input_integrable {d r t : ℕ}
    (a : Symbol d r t)
    (ha : Continuous (fun p : NativeE d × NativeE d => a p.1 p.2))
    (B : ℝ) (hbound : ∀ x η, ‖a x η‖ ≤ B)
    (f : SchwartzMap (NativeE d) (ComplexCoefficient r)) (x : NativeE d) :
    Integrable (fun η => modulated a η (f η) x) := by
  apply (f.integrable.norm.const_mul B).mono'
  · have hp : Continuous (fun η : NativeE d => Composition.phase x η) := by
      simp only [Composition.phase_readback]
      fun_prop
    exact (hp.smul ((ha.comp (continuous_const.prodMk continuous_id)).clm_apply
      f.continuous)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro η
    simp only [modulated, norm_smul, Composition.phase_norm, one_mul]
    exact ((a x η).le_opNorm (f η)).trans
      (mul_le_mul_of_nonneg_right (hbound x η) (norm_nonneg _))

theorem bounded_kernel_pair_integrable {d r t : ℕ}
    (K : Symbol d r t)
    (hK : Continuous (fun p : NativeE d × NativeE d => K p.1 p.2))
    (D : ℝ) (hbound : ∀ ξ η, ‖K ξ η‖ ≤ D)
    (f : SchwartzMap (NativeE d) (ComplexCoefficient r))
    (g : SchwartzMap (NativeE d) (ComplexCoefficient t)) :
    Integrable (fun p : NativeE d × NativeE d => inner ℂ (K p.1 p.2 (f p.2)) (g p.1))
      (volume.prod volume) := by
  apply ((g.integrable.norm.mul_prod f.integrable.norm).const_mul D).mono'
  · exact ((hK.clm_apply (f.continuous.comp continuous_snd)).inner
      (g.continuous.comp continuous_fst)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro p
    have h := ((K p.1 p.2).le_opNorm (f p.2)).trans
      (mul_le_mul_of_nonneg_right (hbound _ _) (norm_nonneg _))
    calc
      _ ≤ ‖K p.1 p.2 (f p.2)‖ * ‖g p.1‖ := norm_inner_le_norm _ _
      _ ≤ (D * ‖f p.2‖) * ‖g p.1‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = _ := by ring

theorem bounded_physical_pair_integrable {d r t : ℕ}
    (a : Symbol d r t)
    (ha : Continuous (fun p : NativeE d × NativeE d => a p.1 p.2))
    (B : ℝ) (hbound : ∀ x η, ‖a x η‖ ≤ B)
    (f : SchwartzMap (NativeE d) (ComplexCoefficient r))
    (g : SchwartzMap (NativeE d) (ComplexCoefficient t)) :
    Integrable (fun p : NativeE d × NativeE d =>
      inner ℂ (modulated a p.1 (f p.1) p.2) (g p.2)) (volume.prod volume) := by
  apply ((f.integrable.norm.mul_prod g.integrable.norm).const_mul B).mono'
  · have hp : Continuous (fun p : NativeE d × NativeE d => Composition.phase p.2 p.1) := by
      simp only [Composition.phase_readback]
      fun_prop
    have ha' := (ha.comp continuous_swap).clm_apply (f.continuous.comp continuous_fst)
    exact ((hp.smul ha').inner (g.continuous.comp continuous_snd)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro p
    have h := ((a p.2 p.1).le_opNorm (f p.1)).trans
      (mul_le_mul_of_nonneg_right (hbound _ _) (norm_nonneg _))
    calc
      _ ≤ ‖modulated a p.1 (f p.1) p.2‖ * ‖g p.2‖ := norm_inner_le_norm _ _
      _ = ‖a p.2 p.1 (f p.1)‖ * ‖g p.2‖ := by
        simp only [modulated, norm_smul, Composition.phase_norm, one_mul]
      _ ≤ (B * ‖f p.1‖) * ‖g p.2‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = _ := by ring

/-- The actual x/Fourier-kernel Fubini identity on the original tests.
The two swaps are justified by explicit L1 products of Schwartz norms. -/
theorem originalOp_pairing {d r t : ℕ} (a : Symbol d r t)
    (ha : Continuous (fun p : NativeE d × NativeE d => a p.1 p.2))
    (hai : ∀ η, Integrable (fun x => a x η) volume)
    (hK : Continuous (fun p : NativeE d × NativeE d => spatialKernel a p.1 p.2))
    (B D : ℝ) (hab : ∀ x η, ‖a x η‖ ≤ B) (hKb : ∀ ξ η, ‖spatialKernel a ξ η‖ ≤ D)
    (f : SignedTests.Test d r) (g : SignedTests.Test d t) :
    (∫ ξ, inner ℂ (frequencyOp a f ξ) (testFourier d t g ξ)) =
      ∫ x, inner ℂ (originalOp a f x) (complexTest d t g x) := by
  calc
    _ = ∫ ξ, ∫ η, inner ℂ (spatialKernel a ξ η (testFourier d r f η))
        (testFourier d t g ξ) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro ξ
      exact (integral_inner_left _
        (bounded_kernel_input_integrable _ hK D hKb (testFourier d r f) ξ) _).symm
    _ = ∫ η, ∫ ξ, inner ℂ (spatialKernel a ξ η (testFourier d r f η))
        (testFourier d t g ξ) :=
      integral_integral_swap (bounded_kernel_pair_integrable _ hK D hKb
        (testFourier d r f) (testFourier d t g))
    _ = ∫ η, ∫ x, inner ℂ (modulated a η (testFourier d r f η) x) (complexTest d t g x) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun η => symbol_test_pairing a hai g η _
    _ = ∫ x, ∫ η, inner ℂ (modulated a η (testFourier d r f η) x) (complexTest d t g x) :=
      integral_integral_swap (bounded_physical_pair_integrable a ha B hab
        (testFourier d r f) (complexTest d t g))
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      exact integral_inner_left _
        (bounded_physical_input_integrable a ha B hab (testFourier d r f) x) _

end P046.SymbolOperator
