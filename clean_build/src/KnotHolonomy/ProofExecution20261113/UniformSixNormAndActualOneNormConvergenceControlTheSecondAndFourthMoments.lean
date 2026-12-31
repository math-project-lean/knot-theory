import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.UniformSixNormAndActualOneNormConvergenceControlTheSecondAndFourthMoments

universe u

section
variable {Ω F : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup F]

/-- Convergence in measure passes the uniform sixth-norm bound to the given limit. -/
private theorem six_norm_of_one_limit [IsFiniteMeasure μ]
    (f : ℕ → Ω → F) (v : Lp F 1 μ) (K : ℝ) (hK : 0 ≤ K)
    (hBound : ∀ j, MemLp (f j) 6 μ ∧ (eLpNorm (f j) 6 μ).toReal ≤ K)
    (hOne : Tendsto (fun j => ∫ p, ‖f j p - v p‖ ∂μ) atTop (𝓝 0)) :
    MemLp (⇑v) 6 μ ∧ (eLpNorm (⇑v) 6 μ).toReal ≤ K := by
  have hMemOne (j : ℕ) : MemLp (fun p => f j p - v p) 1 μ :=
    ((hBound j).1.mono_exponent (by norm_num)).sub (Lp.memLp v)
  have hOneEq (j : ℕ) : eLpNorm (fun p => f j p - v p) 1 μ =
      ENNReal.ofReal (∫ p, ‖f j p - v p‖ ∂μ) := by
    have hMeas := (hMemOne j).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_enorm hMeas, integral_norm_eq_lintegral_enorm hMeas]
    refine (ENNReal.ofReal_toReal ?_).symm
    rw [← eLpNorm_one_eq_lintegral_enorm hMeas]
    exact (hMemOne j).eLpNorm_ne_top
  have hOneNorm : Tendsto (fun j => eLpNorm (fun p => f j p - v p) 1 μ) atTop (𝓝 0) := by
    simp_rw [hOneEq]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hOne
  have hMeas (j : ℕ) := (hBound j).1.aestronglyMeasurable
  have hInMeasure : TendstoInMeasure μ f atTop (⇑v) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 1) (by norm_num) hOneNorm
  have hUniform (j : ℕ) : eLpNorm (f j) 6 μ ≤ ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_toReal (hBound j).1.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (hBound j).2
  have hLimitNorm : eLpNorm (⇑v) 6 μ ≤ ENNReal.ofReal K :=
    eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hUniform) hInMeasure hMeas
  refine ⟨hLimitNorm.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  rw [← ENNReal.toReal_ofReal hK]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hLimitNorm

/-- Turn a finite L⁶ norm back into the integral of the sixth power. -/
private theorem integral_pow_six_eq {g : Ω → F} (hg : MemLp g 6 μ) :
    (∫ p, ‖g p‖ ^ 6 ∂μ) = (eLpNorm g 6 μ).toReal ^ 6 := by
  have hNonneg : 0 ≤ ∫ p, ‖g p‖ ^ 6 ∂μ :=
    integral_nonneg fun p => pow_nonneg (norm_nonneg _) _
  rw [hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hNonneg _), ← Real.rpow_natCast,
    ← Real.rpow_mul hNonneg]
  norm_num

/-- An L¹ term controls values below the cutoff, and the sixth moment controls the tail. -/
private theorem moment_cutoff {q : ℕ} (hq₁ : 1 ≤ q) (hq₄ : q ≤ 4)
    {a R : ℝ} (ha : 0 ≤ a) (hR : 1 ≤ R) :
    a ^ q ≤ R ^ 3 * a + a ^ 6 / R ^ 2 := by
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  by_cases hSmall : a ≤ R
  · have hPow : a ^ (q - 1) ≤ R ^ 3 :=
      (pow_le_pow_left₀ ha hSmall (q - 1)).trans (pow_le_pow_right₀ hR (by omega))
    have hStep : q - 1 + 1 = q := by omega
    calc
      a ^ q = a ^ (q - 1) * a := by rw [← pow_succ, hStep]
      _ ≤ R ^ 3 * a := mul_le_mul_of_nonneg_right hPow ha
      _ ≤ _ := le_add_of_nonneg_right (div_nonneg (pow_nonneg ha _) (pow_nonneg hR₀ _))
  · have hLarge : R ≤ a := le_of_not_ge hSmall
    have hTail : a ^ 4 ≤ a ^ 6 / R ^ 2 := by
      apply (le_div_iff₀ (pow_pos hRpos _)).2
      calc
        a ^ 4 * R ^ 2 ≤ a ^ 4 * a ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀ hLarge 2) (pow_nonneg ha 4)
        _ = a ^ 6 := by ring
    exact (pow_le_pow_right₀ (hR.trans hLarge) hq₄).trans
      (hTail.trans (le_add_of_nonneg_left (mul_nonneg (pow_nonneg hR₀ _) ha)))

/-- A common bound on the sixth integrals upgrades first-moment convergence for
every integer exponent between two and four. -/
private theorem tendsto_moment_of_one_of_six [IsFiniteMeasure μ]
    (g : ℕ → Ω → F) (q : ℕ) (hq₂ : 2 ≤ q) (hq₄ : q ≤ 4)
    (hSix : ∀ j, MemLp (g j) 6 μ) (C : ℝ)
    (hUniform : ∀ j, (∫ p, ‖g j p‖ ^ 6 ∂μ) ≤ C)
    (hOne : Tendsto (fun j => ∫ p, ‖g j p‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ p, ‖g j p‖ ^ q ∂μ) atTop (𝓝 0) := by
  have hIntOne (j : ℕ) : Integrable (fun p => ‖g j p‖) μ :=
    (memLp_one_iff_integrable.mp ((hSix j).mono_exponent (by norm_num))).norm
  have hIntSix (j : ℕ) : Integrable (fun p => ‖g j p‖ ^ 6) μ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      (hSix j).integrable_norm_rpow (by norm_num) (by norm_num)
  have hIntQ (j : ℕ) : Integrable (fun p => ‖g j p‖ ^ q) μ := by
    have hq : MemLp (g j) (q : ℝ≥0∞) μ := (hSix j).mono_exponent (by exact_mod_cast hq₄.trans (by decide : 4 ≤ 6))
    have hq₀ : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using
      hq.integrable_norm_rpow hq₀ (ENNReal.natCast_ne_top q)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun j =>
      ha.trans_le (integral_nonneg fun p => pow_nonneg (norm_nonneg (g j p)) q)
  · intro ε hε
    let R := max 1 (2 * C / ε + 1)
    have hR : 1 ≤ R := le_max_left _ _
    have hRpos : 0 < R := zero_lt_one.trans_le hR
    have hTail : C / R ^ 2 < ε / 2 := by
      apply (div_lt_iff₀ (pow_pos hRpos 2)).2
      have hRlt : 2 * C / ε < R :=
        (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right _ _)
      have hRmul : 2 * C < R * ε := (div_lt_iff₀ hε).1 hRlt
      have hRsq : R ≤ R ^ 2 := by nlinarith [mul_nonneg hRpos.le (sub_nonneg.mpr hR)]
      have hCmp := mul_le_mul_of_nonneg_right hRsq hε.le
      linarith
    have hScaled : Tendsto (fun j => R ^ 3 * ∫ p, ‖g j p‖ ∂μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using hOne.const_mul (R ^ 3)
    filter_upwards [(tendsto_order.1 hScaled).2 (ε / 2) (by positivity)] with j hj
    have hScaledInt : Integrable (fun p => R ^ 3 * ‖g j p‖) μ :=
      (hIntOne j).const_mul _
    have hTailInt : Integrable (fun p => ‖g j p‖ ^ 6 / R ^ 2) μ :=
      by simpa only [div_eq_mul_inv] using (hIntSix j).mul_const (R ^ 2)⁻¹
    calc
      (∫ p, ‖g j p‖ ^ q ∂μ) ≤
          ∫ p, R ^ 3 * ‖g j p‖ + ‖g j p‖ ^ 6 / R ^ 2 ∂μ :=
        integral_mono (hIntQ j) (hScaledInt.add hTailInt) fun p =>
          moment_cutoff (by omega) hq₄ (norm_nonneg _) hR
      _ = R ^ 3 * (∫ p, ‖g j p‖ ∂μ) + (∫ p, ‖g j p‖ ^ 6 ∂μ) / R ^ 2 := by
        rw [integral_add hScaledInt hTailInt, integral_const_mul, integral_div]
      _ ≤ R ^ 3 * (∫ p, ‖g j p‖ ∂μ) + C / R ^ 2 :=
        add_le_add le_rfl (div_le_div_of_nonneg_right (hUniform j) (sq_nonneg _))
      _ < ε := by linarith

end


theorem strong_one_norm_convergence_and_a_uniform_six_norm_bound_preserve_the_limit_and_force_both_strong_moments :
  ∀ (Ω F : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    [NormedAddCommGroup F] [NormedSpace ℝ F],
    ∀ (f : ℕ → Ω → F) (v : Lp F 1 μ) (K : ℝ), 0 ≤ K →
      (∀ j, MemLp (f j) 6 μ ∧ (eLpNorm (f j) 6 μ).toReal ≤ K) →
      Tendsto (fun j => ∫ p, ‖f j p - v p‖ ∂μ) atTop (𝓝 0) →
      MemLp (⇑v) 6 μ ∧ (eLpNorm (⇑v) 6 μ).toReal ≤ K ∧
      (∀ j, MemLp (fun p => f j p - v p) 2 μ ∧ MemLp (fun p => f j p - v p) 4 μ) ∧
      Tendsto (fun j => ∫ p, ‖f j p - v p‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ p, ‖f j p - v p‖ ^ 4 ∂μ) atTop (𝓝 0) := by
  intro Ω F _ μ _ _ _ f v K hK hBound hOne
  obtain ⟨hv, hvNorm⟩ := six_norm_of_one_limit f v K hK hBound hOne
  let g : ℕ → Ω → F := fun j p => f j p - v p
  have hDiff (j : ℕ) : MemLp (g j) 6 μ := (hBound j).1.sub hv
  have hDiffNorm (j : ℕ) : (eLpNorm (g j) 6 μ).toReal ≤ K + K := by
    have hNorm : eLpNorm (g j) 6 μ ≤ eLpNorm (f j) 6 μ + eLpNorm (⇑v) 6 μ :=
      eLpNorm_sub_le (f := f j) (g := ⇑v) (by norm_num)
    have hSum : eLpNorm (f j) 6 μ + eLpNorm (⇑v) 6 μ ≠ (⊤ : ℝ≥0∞) :=
      ENNReal.add_ne_top.mpr ⟨(hBound j).1.eLpNorm_ne_top, hv.eLpNorm_ne_top⟩
    have hReal := ENNReal.toReal_mono hSum hNorm
    rw [ENNReal.toReal_add (hBound j).1.eLpNorm_ne_top hv.eLpNorm_ne_top] at hReal
    exact hReal.trans (add_le_add (hBound j).2 hvNorm)
  have hUniform (j : ℕ) : (∫ p, ‖g j p‖ ^ 6 ∂μ) ≤ (K + K) ^ 6 := by
    rw [integral_pow_six_eq (hDiff j)]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hDiffNorm j) 6
  refine ⟨hv, hvNorm, fun j => ⟨(hDiff j).mono_exponent (by norm_num),
    (hDiff j).mono_exponent (by norm_num)⟩, ?_, ?_⟩
  · exact tendsto_moment_of_one_of_six g 2 (by decide) (by decide)
      hDiff ((K + K) ^ 6) hUniform hOne
  · exact tendsto_moment_of_one_of_six g 4 (by decide) (by decide)
      hDiff ((K + K) ^ 6) hUniform hOne

end KnotHolonomy.ProofExecution20261113.UniformSixNormAndActualOneNormConvergenceControlTheSecondAndFourthMoments
