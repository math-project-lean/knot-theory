import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframe
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCutoffEnergy
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCutoffLimits
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold
open scoped _root_.Topology ContDiff Manifold Matrix BigOperators ENNReal NNReal
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17200000
set_option synthInstance.maxHeartbeats 660000
set_option maxRecDepth 13000
open KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
set_option maxHeartbeats 22800000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCutoffFluxAgainstAnySquareIntegrableControlVanishes

open KnotHolonomy.Dots.Development.ReferenceConnection

private theorem scaledFluxBound {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (A H D Q : P → ℝ) (C r : ℝ) (hr : 0 < r)
    (hA : Integrable A μ) (hH : Integrable H μ) (hzero : (∫ p, H p ∂μ) = 0)
    (hD : Integrable D μ) (hd : ∀ p, 0 ≤ D p) (hQ : Integrable (fun p => Q p ^ 2) μ)
    (herr : ∀ p, |H p - A p| ≤ C * Real.sqrt (D p) * |Q p|) :
    r * ‖∫ p, A p ∂μ‖ ≤ C ^ 2 * (∫ p, D p ∂μ) + r ^ 2 * (∫ p, Q p ^ 2 ∂μ) := by
  have hpoint (p : P) : r * ‖H p - A p‖ ≤ C ^ 2 * D p + r ^ 2 * Q p ^ 2 := by
    rw [Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (herr p) hr.le).trans ?_
    let a := C * Real.sqrt (D p)
    let b := r * |Q p|
    calc
      _ = a * b := by dsimp [a, b]; ring
      _ ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
      _ = _ := by
        dsimp [a, b]
        rw [mul_pow, Real.sq_sqrt (hd p), mul_pow, sq_abs]
  calc
    _ = r * ‖∫ p, H p - A p ∂μ‖ := by rw [integral_sub hH hA, hzero, zero_sub, norm_neg]
    _ ≤ r * (∫ p, ‖H p - A p‖ ∂μ) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hr.le
    _ = ∫ p, r * ‖H p - A p‖ ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ p, C ^ 2 * D p + r ^ 2 * Q p ^ 2 ∂μ :=
      integral_mono ((hH.sub hA).norm.const_mul r)
        ((hD.const_mul (C ^ 2)).add (hQ.const_mul (r ^ 2))) hpoint
    _ = _ := by
      rw [integral_add (hD.const_mul (C ^ 2)) (hQ.const_mul (r ^ 2)),
        integral_const_mul, integral_const_mul]

theorem the_true_cutoff_differential_is_small_and_any_integrable_density_with_only_a_square_integrable_flux_error_has_zero_total_integral :
  ∀ (K : Representative) (ν : ℝ), 0 < ν →
    let μ := patchedConeMeasure K ν
    let X := complementCoordinates K 1
    let U : Set R3 := complementCoordinateOpen K 1
    let e := patchedConeFrame K ν 1
    (∀ᶠ L : ℝ in atTop, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (nativeCutoff K L) ∧
      HasCompactSupport (nativeCutoff K L) ∧ ∀ (p : Complement K) (j : Fin 3),
        |mvfderiv (𝓡 3) (nativeCutoff K L) p (e p j)| ≤ Real.sqrt (nativeEnergy K ν 1 L p)) ∧
    ∀ (G Q : Complement K → ℝ) (C : ℝ), Integrable G μ → MemLp Q 2 μ → 0 ≤ C →
      (∀ᶠ L : ℝ in atTop, ∃ H : Complement K → ℝ, Integrable H μ ∧ (∫ p, H p ∂μ) = 0 ∧
        ∀ p, |H p - nativeCutoff K L p * G p| ≤ C * Real.sqrt (nativeEnergy K ν 1 L p) * |Q p|) →
      (∫ p, G p ∂μ) = 0 := by
  intro K ν hν μ _X _U e
  have hcut : ∀ᶠ L : ℝ in atTop, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (nativeCutoff K L) ∧
      HasCompactSupport (nativeCutoff K L) ∧ ∀ (p : Complement K) (j : Fin 3),
        |mvfderiv (𝓡 3) (nativeCutoff K L) p (e p j)| ≤ Real.sqrt (nativeEnergy K ν 1 L p) := by
    filter_upwards [nativeCutoff_eventually_admissible K] with L hL
    have houter := hL.2.trans (innerRadius_lt_outerRadius K)
    have hsmall : Real.exp (-2 * L) ≤ tubeRadius K :=
      (Real.exp_le_exp.mpr (show -2 * L ≤ -L by linarith [hL.1])).trans
        (houter.trans (outerRadius_lt_tubeRadius K)).le
    refine ⟨nativeCutoff_contMDiff K hL.1 houter.le, nativeCutoff_hasCompactSupport K hL.1 hsmall, ?_⟩
    intro p j
    apply Real.abs_le_sqrt
    rw [sq, nativeEnergy, patchedConeCometric_eq_frame_sum K hν.ne']
    exact Finset.single_le_sum (f := fun i =>
      mvfderiv (𝓡 3) (nativeCutoff K L) p (e p i) *
      mvfderiv (𝓡 3) (nativeCutoff K L) p (e p i))
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
  refine ⟨hcut, ?_⟩
  intro G Q C hG hQ _hC herr
  let A := fun (L : ℝ) (p : Complement K) => nativeCutoff K L p * G p
  have hmeas : ∀ᶠ L in atTop, AEStronglyMeasurable (A L) μ := by
    filter_upwards [hcut] with L hL
    exact hL.1.continuous.aestronglyMeasurable.mul hG.aestronglyMeasurable
  have hdom (L : ℝ) : ∀ᵐ p ∂μ, ‖A L p‖ ≤ ‖G p‖ := by
    filter_upwards with p
    have h := nativeCutoff_range K L p
    dsimp only [A]
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h.1]
    exact mul_le_of_le_one_left (norm_nonneg _) h.2
  have hlim : ∀ᵐ p ∂μ, Tendsto (fun L => A L p) atTop (𝓝 (G p)) := by
    filter_upwards with p
    apply tendsto_const_nhds.congr'
    filter_upwards [nativeCutoff_eventually_one K p] with L hL
    simp only [A, hL, one_mul]
  have htotal := tendsto_integral_filter_of_dominated_convergence (fun p => ‖G p‖)
    hmeas (Eventually.of_forall hdom) hG.norm hlim
  let B := ∫ p, Q p ^ 2 ∂μ
  have hbound (r : ℝ) (hr : 0 < r) : ‖∫ p, G p ∂μ‖ ≤ r * B := by
    have hright : Tendsto
        (fun L => C ^ 2 * (∫ p, nativeEnergy K ν 1 L p ∂μ) + r ^ 2 * B)
        atTop (𝓝 (r ^ 2 * B)) := by
      simpa only [mul_zero, zero_add] using
        ((nativeEnergy_tendsto_zero K hν 1).const_mul (C ^ 2)).add_const (r ^ 2 * B)
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [← mul_assoc, ← sq]
    apply le_of_tendsto_of_tendsto (htotal.norm.const_mul r) hright
    filter_upwards [nativeCutoff_eventually_admissible K, hmeas, herr] with L hL hA hex
    obtain ⟨H, hH, hz, hflux⟩ := hex
    exact scaledFluxBound μ (A L) H (nativeEnergy K ν 1 L) Q C r hr
      (hG.mono hA (hdom L)) hH hz (nativeEnergy_integrable K hL.1 hν 1 hL.2)
      (nativeEnergy_nonneg K hL.1 hν.ne' 1 hL.2) hQ.integrable_sq hflux
  have hsmall : Tendsto (fun r : ℝ => r * B) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using ht.mul_const B
  apply norm_le_zero_iff.mp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hsmall
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact hbound r hr

end KnotHolonomy.ProofExecution20261113.OriginalNativeCutoffFluxAgainstAnySquareIntegrableControlVanishes
