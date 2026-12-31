import KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct
import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallQuadraticCurvatureHasItsActualCriticalProducts
import KnotHolonomy.ProofExecution20261113.OriginalMovingPlateauRetainsItsActualStrongCurvatureMass
import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
import KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalLogNeckHasItsActualSignedMassDefectVariation

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal NNReal Topology BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalCompactAdjointSobolevCoulombProduct
  (original_unit_ball_weak_adjoint_first_jets_have_smooth_density_and_critical_bound)
open private compact_test_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph

namespace KnotHolonomy.ProofExecution20261113.OriginalAffineWeakPhysicalBallHasItsSameSmoothCurvatureAndUniformMassRead

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

private abbrev UnitW := Metric.ball (0 : E4) 1
private abbrev Unitμ := (volume : Measure E4).restrict UnitW
private abbrev Dx {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : E4 → W) (i : Fin 4) (x : E4) : W := fderiv ℝ F x (S4StereographicMetric.basis i)

private theorem continuous_native_directional {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : E4 → W} (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) (i : Fin 4) : Continuous (Dx F i) :=
  (hF.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem actual_smooth_test_Ibp_on_the_same_unit_ball (F : E4 → V)
    (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) (ψ : E4 → ℝ) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    (hψc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ UnitW) (i : Fin 4) :
    (∫ x, ψ x • Dx F i x ∂Unitμ) = -(∫ x, Dx ψ i x • F x ∂Unitμ) := by
  have hDerivSupp : tsupport (Dx ψ i) ⊆ UnitW :=
    (tsupport_fderiv_apply_subset ℝ _).trans hs
  have hψDc : HasCompactSupport (Dx ψ i) := hψc.fderiv_apply ℝ _
  have h₁ : Integrable (fun x : E4 => Dx ψ i x • F x) volume :=
    ((continuous_native_directional hψ i).smul hF.continuous).integrable_of_hasCompactSupport hψDc.smul_right
  have h₂ : Integrable (fun x : E4 => ψ x • Dx F i x) volume :=
    (hψ.continuous.smul (continuous_native_directional hF i)).integrable_of_hasCompactSupport hψc.smul_right
  have h₃ : Integrable (fun x : E4 => ψ x • F x) volume :=
    (hψ.continuous.smul hF.continuous).integrable_of_hasCompactSupport hψc.smul_right
  have hLeft : (∫ x : E4, ψ x • Dx F i x ∂Unitμ) = ∫ x : E4, ψ x • Dx F i x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),zero_smul]
  have hRight : (∫ x : E4, Dx ψ i x • F x ∂Unitμ) = ∫ x : E4, Dx ψ i x • F x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hDerivSupp h)),zero_smul]
  rw [hLeft,hRight]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable h₁ h₂ h₃
    (fun x _ => hψ.differentiable (by simp) x) (fun x _ => hF.differentiable (by simp) x)

private theorem same_unit_scaled_test_is_integrable (φ : E4 → ℝ) (hφ : Continuous φ)
    (u : E4 → V) (h : MemLp u 2 Unitμ) : Integrable (fun x => φ x • u x) Unitμ :=
  compact_test_integrable (isCompact_closedBall (0 : E4) 1)
    Metric.isOpen_ball.measurableSet Metric.ball_subset_closedBall hφ h

/-- The density sequence in the original weak first jet theorem is also a critical L4
    approximation: it is evaluated in the very same Sobolev estimate on its differences. -/
theorem actual_same_original_unit_weak_adjoint_pair_has_one_smooth_critical_approximation
    (u : E4 → V) (v : Fin 4 → E4 → V)
    (hu : MemLp u 2 Unitμ) (hv : ∀ i, MemLp (v i) 2 Unitμ)
    (hWeak : ∀ (ψ : E4 → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) ψ → HasCompactSupport ψ → tsupport ψ ⊆ UnitW →
      ∀ i : Fin 4, (∫ x, ψ x • v i x ∂Unitμ) = -(∫ x, Dx ψ i x • u x ∂Unitμ)) :
    MemLp u 4 Unitμ ∧ ∃ f : ℕ → E4 → V,
      (∀ n, ContDiff ℝ (↑(⊤ : ℕ∞)) (f n) ∧ HasCompactSupport (f n)) ∧
      (∀ n, MemLp (f n) 4 Unitμ) ∧
      Tendsto (fun n => eLpNorm (fun x => f n x - u x) 4 Unitμ) atTop (𝓝 0) ∧
      (∀ i n, MemLp (Dx (f n) i) 2 Unitμ) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => Dx (f n) i x - v i x) 2 Unitμ) atTop (𝓝 0) := by
  classical
  let ep : ℝ≥0∞ := ENNReal.ofReal 2
  let eq4 : ℝ≥0∞ := ENNReal.ofReal (4 * (2 : ℝ) / (4 - 2))
  have hp : ep = 2 := by norm_num [ep]
  have hq : eq4 = 4 := by norm_num [eq4]
  letI _hExpFact : Fact (1 ≤ ep) := ⟨by rw [hp]; norm_num⟩
  let H := Lp V ep Unitμ
  have huP : MemLp u ep Unitμ := by rw [hp]; exact hu
  have hvP (i : Fin 4) : MemLp (v i) ep Unitμ := by rw [hp]; exact hv i
  let U : H := huP.toLp u
  let J : Fin 4 → H := fun i => (hvP i).toLp (v i)
  have hU : (fun x => U x) =ᵐ[Unitμ] u := huP.coeFn_toLp
  have hJ (i : Fin 4) : (fun x => J i x) =ᵐ[Unitμ] v i := (hvP i).coeFn_toLp
  obtain ⟨C,hC,hSource⟩ := original_unit_ball_weak_adjoint_first_jets_have_smooth_density_and_critical_bound
    2 (by norm_num) (by norm_num)
  have hWeakU (ψ : E4 → ℝ) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hψc : HasCompactSupport ψ)
      (hs : tsupport ψ ⊆ UnitW) (i : Fin 4) :
      (∫ x, ψ x • J i x ∂Unitμ) = -(∫ x, Dx ψ i x • U x ∂Unitμ) := by
    calc
      _ = ∫ x, ψ x • v i x ∂Unitμ := integral_congr_ae ((hJ i).mono (fun x hx => congrArg (ψ x • ·) hx))
      _ = -(∫ x, Dx ψ i x • u x ∂Unitμ) := hWeak ψ hψ hψc hs i
      _ = _ := congrArg Neg.neg (integral_congr_ae (hU.symm.mono (fun x hx => congrArg (Dx ψ i x • ·) hx)))
  obtain ⟨hu4,_,f,hSf,hStrong0,hStrong1⟩ := hSource U J hWeakU
  have hu4' : MemLp u 4 Unitμ :=
    (congrArg (fun p : ℝ≥0∞ => MemLp u p Unitμ) hq).mp ((memLp_congr_ae hU).mp hu4)
  have hf4 (n : ℕ) : MemLp (f n) 4 Unitμ :=
    ((hSf n).1.continuous.memLp_of_hasCompactSupport (μ := (volume : Measure E4)) (hSf n).2).restrict _
  have hfP (n : ℕ) : MemLp (f n) ep Unitμ :=
    ((hSf n).1.continuous.memLp_of_hasCompactSupport (μ := (volume : Measure E4)) (hSf n).2).restrict _
  have hfJP (i : Fin 4) (n : ℕ) : MemLp (Dx (f n) i) ep Unitμ :=
    ((continuous_native_directional (hSf n).1 i).memLp_of_hasCompactSupport
      (μ := (volume : Measure E4)) ((hSf n).2.fderiv_apply ℝ _)).restrict _
  let fP : ℕ → H := fun n => (hfP n).toLp (f n)
  let fJ : Fin 4 → ℕ → H := fun i n => (hfJP i n).toLp (Dx (f n) i)
  have hfa (n : ℕ) : (fun x => fP n x) =ᵐ[Unitμ] f n := (hfP n).coeFn_toLp
  have hfja (i : Fin 4) (n : ℕ) : (fun x => fJ i n x) =ᵐ[Unitμ] Dx (f n) i := (hfJP i n).coeFn_toLp
  have hE0 : Tendsto fP atTop (𝓝 U) := by
    simpa only [Lp.toLp_coeFn] using
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hfP (fun x => U x) (Lp.memLp U)).2 hStrong0
  have hEJ (i : Fin 4) : Tendsto (fJ i) atTop (𝓝 (J i)) := by
    simpa only [Lp.toLp_coeFn] using
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => Dx (f n) i) (hfJP i)
        (fun x => J i x) (Lp.memLp (J i))).2 (hStrong1 i)
  have hNorm0 : Tendsto (fun n => ‖fP n - U‖) atTop (𝓝 0) := by
    simpa only [dist_self,dist_eq_norm] using (hE0.dist (tendsto_const_nhds (x := U)))
  have hNormJ (i : Fin 4) : Tendsto (fun n => ‖fJ i n - J i‖) atTop (𝓝 0) := by
    simpa only [dist_self,dist_eq_norm] using ((hEJ i).dist (tendsto_const_nhds (x := J i)))
  have hSum : Tendsto (fun n => ∑ i : Fin 4, ‖fJ i n - J i‖) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.univ : Finset (Fin 4)) (fun i _ => hNormJ i)
  have hNorm : Tendsto (fun n => C * (‖fP n - U‖ + ∑ i : Fin 4, ‖fJ i n - J i‖)) atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using (tendsto_const_nhds (x := C)).mul (hNorm0.add hSum)
  have hWeakSub (n : ℕ) (ψ : E4 → ℝ) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
      (hψc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ UnitW) (i : Fin 4) :
      (∫ x, ψ x • (fJ i n - J i) x ∂Unitμ) = -(∫ x, Dx ψ i x • (fP n - U) x ∂Unitμ) := by
    have hA0 := (Lp.coeFn_sub (fP n) U).trans ((hfa n).sub hU)
    have hAJ := (Lp.coeFn_sub (fJ i n) (J i)).trans ((hfja i n).sub (hJ i))
    have hFJ2 : MemLp (Dx (f n) i) 2 Unitμ :=
      (congrArg (fun p : ℝ≥0∞ => MemLp (Dx (f n) i) p Unitμ) hp).mp (hfJP i n)
    have hF2 : MemLp (f n) 2 Unitμ :=
      (congrArg (fun p : ℝ≥0∞ => MemLp (f n) p Unitμ) hp).mp (hfP n)
    have hψD := continuous_native_directional hψ i
    rw [integral_congr_ae (hAJ.mono (fun x hx => congrArg (ψ x • ·) hx)),
      integral_congr_ae (hA0.mono (fun x hx => congrArg (Dx ψ i x • ·) hx))]
    simp only [Pi.sub_apply,smul_sub]
    rw [integral_sub (same_unit_scaled_test_is_integrable ψ hψ.continuous _ hFJ2)
          (same_unit_scaled_test_is_integrable ψ hψ.continuous _ (hv i)),
        integral_sub (same_unit_scaled_test_is_integrable (Dx ψ i) hψD _ hF2)
          (same_unit_scaled_test_is_integrable (Dx ψ i) hψD _ hu),
        actual_smooth_test_Ibp_on_the_same_unit_ball (f n) (hSf n).1 ψ hψ hψc hs i,
        hWeak ψ hψ hψc hs i]
    abel
  have hRem4 (n : ℕ) : (eLpNorm (fun x => f n x - u x) 4 Unitμ).toReal ≤
      C * (‖fP n - U‖ + ∑ i : Fin 4, ‖fJ i n - J i‖) := by
    have hh := (hSource (fP n - U) (fun i => fJ i n - J i) (hWeakSub n)).2.1
    have he := (Lp.coeFn_sub (fP n) U).trans ((hfa n).sub hU)
    rw [eLpNorm_congr_ae he] at hh
    have hNormEq : eLpNorm (f n - u) eq4 Unitμ = eLpNorm (fun x => f n x - u x) 4 Unitμ :=
      congrArg (fun p : ℝ≥0∞ => eLpNorm (fun x => f n x - u x) p Unitμ) hq
    change (eLpNorm (f n - u) eq4 Unitμ).toReal ≤ _ at hh
    rwa [hNormEq] at hh
  have hRealL4 : Tendsto (fun n => (eLpNorm (fun x => f n x - u x) 4 Unitμ).toReal) atTop (𝓝 0) :=
    squeeze_zero (fun _ => ENNReal.toReal_nonneg) hRem4 hNorm
  have hL4 : Tendsto (fun n => eLpNorm (fun x => f n x - u x) 4 Unitμ) atTop (𝓝 0) := by
    have hENN : Tendsto (fun n => ENNReal.ofReal ((eLpNorm (fun x => f n x - u x) 4 Unitμ).toReal))
        atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp hRealL4
    rw [ENNReal.ofReal_zero] at hENN
    exact hENN.congr (fun n => ENNReal.ofReal_toReal ((hf4 n).sub hu4').eLpNorm_ne_top)
  refine ⟨hu4',f,hSf,hf4,hL4,?_,?_⟩
  · intro i n
    exact (congrArg (fun p : ℝ≥0∞ => MemLp (Dx (f n) i) p Unitμ) hp).mp (hfJP i n)
  · intro i
    have h0 : Tendsto (fun n => eLpNorm (fun x => Dx (f n) i x - J i x) 2 Unitμ) atTop (𝓝 0) := by
      exact (congrArg (fun p : ℝ≥0∞ =>
        Tendsto (fun n => eLpNorm (fun x => Dx (f n) i x - J i x) p Unitμ) atTop (𝓝 0)) hp).mp
        (hStrong1 i)
    refine h0.congr (fun n => ?_)
    exact eLpNorm_congr_ae ((hJ i).mono (fun x hx => congrArg (fun a => Dx (f n) i x - a) hx))


local notation "OriginalNativeAffineWeakRows" =>
  _root_.KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph.OriginalNativeAffineWeakRows
open private affine_ball_pushforward from
  KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph
open private affineHomeomorph affine_distance from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass

private theorem same_physical_ball_is_the_affine_unit_image (c : E4) (r : ℝ) (hr : 0 < r) :
    (fun x : E4 => c + r • x) '' UnitW = Metric.ball c r := by
  let e := affineHomeomorph c r hr.ne'
  have hc : e 0 = c := by change c + r • (0 : E4) = c; simp
  have hpre : e ⁻¹' Metric.ball c r = UnitW := by
    ext x
    change dist (e x) c < r ↔ dist x 0 < 1
    rw [←hc]
    change dist (c + r • x) (c + r • (0 : E4)) < r ↔ dist x 0 < 1
    rw [affine_distance c r hr x 0]
    simpa only [mul_one] using (mul_lt_mul_iff_of_pos_left hr : r * dist x 0 < r * 1 ↔ _)
  change e '' UnitW = Metric.ball c r
  rw [←hpre, Set.image_preimage_eq _ e.surjective]

private theorem actual_physical_inverse_scaled_measure (c : E4) (r : ℝ) (hr : 0 < r) :
    let e := affineHomeomorph c r hr.ne'
    MeasurePreserving (e.symm : E4 → E4) ((volume : Measure E4).restrict (Metric.ball c r))
      (ENNReal.ofReal (r ^ 4) • Unitμ) := by
  intro e
  let α : ℝ≥0∞ := ENNReal.ofReal ((r ^ 4)⁻¹)
  let β : ℝ≥0∞ := ENNReal.ofReal (r ^ 4)
  let ν := (volume : Measure E4).restrict (Metric.ball c r)
  have hForward : MeasurePreserving (e : E4 → E4) Unitμ (α • ν) := by
    have h := affine_ball_pushforward c r hr
    dsimp only at h
    rw [same_physical_ball_is_the_affine_unit_image c r hr] at h
    exact h
  have hInv : MeasurePreserving (e.symm : E4 → E4) (α • ν) Unitμ :=
    MeasurePreserving.symm e.toMeasurableEquiv hForward
  have hba : β * α = 1 := by
    dsimp [β,α]
    rw [← ENNReal.ofReal_mul (show 0 ≤ r ^ 4 by positivity),
      mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), ENNReal.ofReal_one]
  change MeasurePreserving (e.symm : E4 → E4) ν (β • Unitμ)
  refine ⟨hInv.measurable, ?_⟩
  have hm := congrArg (fun m : Measure E4 => β • m) hInv.map_eq
  rw [Measure.map_smul α hInv.measurable.aemeasurable, smul_smul, hba, one_smul] at hm
  exact hm

private theorem same_affine_inverse_transfers_strong_row {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hpT : p ≠ ⊤) (c : E4) (r : ℝ) (hr : 0 < r) (b : ℝ)
    (f : ℕ → E4 → V) (u : E4 → V)
    (hf : ∀ n, MemLp (f n) p Unitμ) (hu : MemLp u p Unitμ)
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - u x) p Unitμ) atTop (𝓝 0)) :
    let e := affineHomeomorph c r hr.ne'
    let ν := (volume : Measure E4).restrict (Metric.ball c r)
    (∀ n, MemLp (fun x => b • f n (e.symm x)) p ν) ∧
    MemLp (fun x => b • u (e.symm x)) p ν ∧
    Tendsto (fun n => eLpNorm (fun x => b • f n (e.symm x) - b • u (e.symm x)) p ν)
      atTop (𝓝 0) := by
  intro e ν
  let β : ℝ≥0∞ := ENNReal.ofReal (r ^ 4)
  have hβ : β ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm := actual_physical_inverse_scaled_measure c r hr
  have hEmb : MeasurableEmbedding (e.symm : E4 → E4) := e.symm.measurableEmbedding
  refine ⟨fun n => (((hf n).smul_measure hβ).comp_measurePreserving hm).const_smul b,
    ((hu.smul_measure hβ).comp_measurePreserving hm).const_smul b, ?_⟩
  have hNorm (n : ℕ) :
      eLpNorm (fun x => b • f n (e.symm x) - b • u (e.symm x)) p ν =
        ‖b‖ₑ * (β ^ (1/p).toReal * eLpNorm (fun x => f n x - u x) p Unitμ) := by
    calc
      _ = ‖b‖ₑ * eLpNorm (fun x => f n (e.symm x) - u (e.symm x)) p ν := by
        simp_rw [← smul_sub]
        exact eLpNorm_const_smul b (fun x : E4 => f n (e.symm x) - u (e.symm x)) p ν
      _ = ‖b‖ₑ * eLpNorm (fun x => f n x - u x) p (Measure.map e.symm ν) := by
        have hmap : eLpNorm ((fun x : E4 => f n x - u x) ∘ (e.symm : E4 → E4)) p ν =
            eLpNorm (fun x : E4 => f n x - u x) p (Measure.map e.symm ν) :=
          hEmb.eLpNorm_map_measure.symm
        exact congrArg (fun z : ℝ≥0∞ => ‖b‖ₑ * z) hmap
      _ = _ := by
        rw [hm.map_eq, eLpNorm_smul_measure_of_ne_zero_of_ne_top hp0 hpT, smul_eq_mul]
  have hPow : β ^ (1/p).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hβ
  simp only [hNorm]
  have h' := ENNReal.Tendsto.const_mul h (Or.inr hPow)
  have hbTop : ‖b‖ₑ ≠ ⊤ := enorm_ne_top
  simpa only [mul_zero] using (ENNReal.Tendsto.const_mul h' (Or.inr hbTop))

private theorem same_affine_native_inverse_explicit (c : E4) (r : ℝ) (hr : 0 < r) :
    ((affineHomeomorph c r hr.ne').symm : E4 → E4) = fun x => r⁻¹ • (x-c) := by
  let e := affineHomeomorph c r hr.ne'
  funext x
  apply e.injective
  rw [e.apply_symm_apply]
  change x = c + r • (r⁻¹ • (x-c))
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  abel

private theorem same_affine_pullback_derivative (c : E4) (r : ℝ) (hr : 0 < r)
    (a : E4 → V) (ha : ContDiff ℝ (↑(⊤ : ℕ∞)) a) (j : Fin 4) (x : E4) :
    let e := affineHomeomorph c r hr.ne'
    Dx (fun z => r⁻¹ • a (e.symm z)) j x = (r ^ 2)⁻¹ • Dx a j (e.symm x) := by
  intro e
  have hInv : HasFDerivAt (e.symm : E4 → E4)
      (r⁻¹ • ContinuousLinearMap.id ℝ E4) x := by
    change HasFDerivAt ((affineHomeomorph c r hr.ne').symm : E4 → E4) _ _
    rw [same_affine_native_inverse_explicit c r hr]
    exact ((hasFDerivAt_id x).sub_const c).const_smul r⁻¹
  have hF := (ha.differentiable (by simp) (e.symm x)).hasFDerivAt
  have he := (hF.comp x hInv).const_smul r⁻¹
  change fderiv ℝ (r⁻¹ • (a ∘ (e.symm : E4 → E4))) x (S4StereographicMetric.basis j) = _
  rw [he.fderiv]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_smul, Dx, ← pow_two, inv_pow]

theorem actual_original_physical_affine_weak_rows_have_one_smooth_critical_approximation
    (K O : Set E4) (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V) (c : E4) (r : ℝ)
    (hK : IsCompact K) (hO : IsOpen O) (hOK : O ⊆ K) (hr : 0 < r)
    (hWO : Metric.ball c r ⊆ O) (hWeak : OriginalNativeAffineWeakRows K O A J) :
    let ν := (volume : Measure E4).restrict (Metric.ball c r)
    ∃ B : ℕ → Fin 4 → E4 → V,
      (∀ n i, ContDiff ℝ (↑(⊤ : ℕ∞)) (B n i) ∧ HasCompactSupport (B n i)) ∧
      (∀ i, MemLp (A i) 4 ν ∧ (∀ n, MemLp (B n i) 4 ν) ∧
        Tendsto (fun n => eLpNorm (fun x => B n i x - A i x) 4 ν) atTop (𝓝 0)) ∧
      ∀ j i, MemLp (J j i) 2 ν ∧ (∀ n, MemLp (Dx (B n i) j) 2 ν) ∧
        Tendsto (fun n => eLpNorm (fun x => Dx (B n i) j x - J j i x) 2 ν) atTop (𝓝 0) := by
  classical
  intro ν
  let e := affineHomeomorph c r hr.ne'
  have hImage := same_physical_ball_is_the_affine_unit_image c r hr
  have hUnit := _root_.KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph.the_actual_affine_unit_ball_keeps_its_original_weak_rows
    K O A J c r hK hO hOK hr (by rwa [hImage]) hWeak
  let Au := fun (i : Fin 4) (x : E4) => r • A i (e x)
  let Ju := fun (j i : Fin 4) (x : E4) => r ^ 2 • J j i (e x)
  change OriginalNativeAffineWeakRows UnitW UnitW Au Ju at hUnit
  have hApprox (i : Fin 4) :=
    actual_same_original_unit_weak_adjoint_pair_has_one_smooth_critical_approximation
      (Au i) (fun j => Ju j i) (hUnit.1 i) (fun j => hUnit.2.1 j i)
        (fun ψ hψ hψc hψs j => hUnit.2.2 ψ hψ hψc hψs j i)
  have hAu (i : Fin 4) := (hApprox i).1
  choose f hf using fun i => (hApprox i).2
  let B (n : ℕ) (i : Fin 4) (x : E4) := r⁻¹ • f i n (e.symm x)
  have hTU : ContDiff ℝ (↑(⊤ : ℕ∞)) (e.symm : E4 → E4) := by
    change ContDiff ℝ (↑(⊤ : ℕ∞)) ((affineHomeomorph c r hr.ne').symm : E4 → E4)
    rw [same_affine_native_inverse_explicit c r hr]
    exact (contDiff_id.sub contDiff_const).const_smul _
  have hAEqual (i : Fin 4) : (fun x => r⁻¹ • Au i (e.symm x)) = A i := by
    funext x; dsimp only [Au]; rw [e.apply_symm_apply,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  have hJEqual (j i : Fin 4) : (fun x => (r ^ 2)⁻¹ • Ju j i (e.symm x)) = J j i := by
    funext x; dsimp only [Ju]; rw [e.apply_symm_apply,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),one_smul]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro n i
    have hcomp : HasCompactSupport (f i n ∘ e.symm) := ((hf i).1 n).2.comp_homeomorph e.symm
    refine ⟨(((hf i).1 n).1.comp hTU).const_smul _, ?_⟩
    exact hcomp.comp_left (smul_zero _)
  · intro i
    have hh := same_affine_inverse_transfers_strong_row
      (show (4 : ℝ≥0∞) ≠ 0 by norm_num) (by norm_num) c r hr r⁻¹
      (f i) (Au i) (hf i).2.1 (hAu i) (hf i).2.2.1
    change (∀ n, MemLp (B n i) 4 ν) ∧
      MemLp (fun x => r⁻¹ • Au i (e.symm x)) 4 ν ∧
      Tendsto (fun n => eLpNorm (fun x => B n i x - r⁻¹ • Au i (e.symm x)) 4 ν) atTop (𝓝 0) at hh
    obtain ⟨hn,hu,hl⟩ := hh
    rw [hAEqual i] at hu
    have hlim : Tendsto (fun n => eLpNorm (fun x => B n i x - A i x) 4 ν) atTop (𝓝 0) := by
      refine hl.congr (fun n => congrArg (fun u : E4 → V => eLpNorm (fun x => B n i x - u x) 4 ν) (hAEqual i))
    exact ⟨hu,hn,hlim⟩
  · intro j i
    have hh := same_affine_inverse_transfers_strong_row
      (show (2 : ℝ≥0∞) ≠ 0 by norm_num) (by norm_num) c r hr (r^2)⁻¹
      (fun n => Dx (f i n) j) (Ju j i) ((hf i).2.2.2.1 j) (hUnit.2.1 j i) ((hf i).2.2.2.2 j)
    have hD (n : ℕ) : (fun x => (r^2)⁻¹ • Dx (f i n) j (e.symm x)) = Dx (B n i) j :=
      (funext (same_affine_pullback_derivative c r hr (f i n) ((hf i).1 n).1 j)).symm
    refine ⟨?_, ?_, ?_⟩
    · have hu := hh.2.1
      change MemLp (fun x => (r^2)⁻¹ • Ju j i (e.symm x)) 2 ν at hu
      rwa [hJEqual j i] at hu
    · intro n
      have hn := hh.1 n
      change MemLp (fun x => (r^2)⁻¹ • Dx (f i n) j (e.symm x)) 2 ν at hn
      rwa [hD n] at hn
    · refine hh.2.2.congr (fun n => ?_)
      change eLpNorm (fun x => (r^2)⁻¹ • Dx (f i n) j (e.symm x) - (r^2)⁻¹ • Ju j i (e.symm x)) 2 ν =
        eLpNorm (fun x => Dx (B n i) j x - J j i x) 2 ν
      exact congrArg₂ (fun b u : E4 → V => eLpNorm (fun x => b x - u x) 2 ν) (hD n) (hJEqual j i)

local notation "curvatureRow" => _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow
local notation "bracket" => _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.bracket

local instance b2868_factTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance b2868_factFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem strong_rows_toLp_of_eLpNorm_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {ν : Measure E4}
    (u : ℕ → E4 → V) (v : E4 → V)
    (hu : ∀ n, MemLp (u n) p ν) (hv : MemLp v p ν)
    (h : Tendsto (fun n => eLpNorm (fun x => u n x - v x) p ν) atTop (𝓝 0)) :
    Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 (hv.toLp v)) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu v hv).2 h

private theorem strong_eLpNorm_zero_of_tendsto_same_Lp_rows {p : ℝ≥0∞} [Fact (1 ≤ p)] {ν : Measure E4}
    (u : ℕ → Lp V p ν) (v : Lp V p ν)
    (u₀ : ℕ → E4 → V) (v₀ : E4 → V)
    (hu : ∀ n, (fun x => u n x) =ᵐ[ν] u₀ n) (hv : (fun x => v x) =ᵐ[ν] v₀)
    (h : Tendsto u atTop (𝓝 v)) :
    (∀ n, MemLp (u₀ n) p ν) ∧ MemLp v₀ p ν ∧
      Tendsto (fun n => eLpNorm (fun x => u₀ n x - v₀ x) p ν) atTop (𝓝 0) := by
  refine ⟨fun n => (memLp_congr_ae (hu n)).mp (Lp.memLp (u n)), (memLp_congr_ae hv).mp (Lp.memLp v), ?_⟩
  have h0 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n x => u n x)
    (fun n => Lp.memLp (u n)) (fun x => v x) (Lp.memLp v)).1 (by simpa only [Lp.toLp_coeFn] using h)
  refine h0.congr (fun n => eLpNorm_congr_ae ((hu n).sub hv))

private theorem actual_same_native_curvature_rows_converge_from_critical_rows
    (ν : Measure E4) (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (B : ℕ → Fin 4 → E4 → V) (D : ℕ → Fin 4 → Fin 4 → E4 → V)
    (hA : ∀ i, MemLp (A i) 4 ν ∧ (∀ n, MemLp (B n i) 4 ν) ∧
      Tendsto (fun n => eLpNorm (fun x => B n i x - A i x) 4 ν) atTop (𝓝 0))
    (hJ : ∀ j i, MemLp (J j i) 2 ν ∧ (∀ n, MemLp (D n j i) 2 ν) ∧
      Tendsto (fun n => eLpNorm (fun x => D n j i x - J j i x) 2 ν) atTop (𝓝 0)) :
    let F (i j : Fin 4) (x : E4) := curvatureRow (fun k => A k x) (fun k l => J k l x) i j
    let Fs (n : ℕ) (i j : Fin 4) (x : E4) :=
      curvatureRow (fun k => B n k x) (fun k l => D n k l x) i j
    ∀ i j, MemLp (F i j) 2 ν ∧ (∀ n, MemLp (Fs n i j) 2 ν) ∧
      Tendsto (fun n => eLpNorm (fun x => Fs n i j x - F i j x) 2 ν) atTop (𝓝 0) := by
  intro F Fs
  let a (i : Fin 4) : Lp V 4 ν := (hA i).1.toLp (A i)
  let b (n : ℕ) (i : Fin 4) : Lp V 4 ν := ((hA i).2.1 n).toLp (B n i)
  let w (j i : Fin 4) : Lp V 2 ν := (hJ j i).1.toLp (J j i)
  let d (n : ℕ) (j i : Fin 4) : Lp V 2 ν := ((hJ j i).2.1 n).toLp (D n j i)
  have hab : Tendsto b atTop (𝓝 a) := tendsto_pi_nhds.2 fun i =>
    strong_rows_toLp_of_eLpNorm_zero (fun n => B n i) (A i) (hA i).2.1 (hA i).1 (hA i).2.2
  have hwd (j i : Fin 4) : Tendsto (fun n => d n j i) atTop (𝓝 (w j i)) :=
    strong_rows_toLp_of_eLpNorm_zero (fun n => D n j i) (J j i)
      (hJ j i).2.1 (hJ j i).1 (hJ j i).2.2
  obtain ⟨Q,hQ,_,_,hLip⟩ :=
    _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallQuadraticCurvatureHasItsActualCriticalProducts.the_actual_ball_quadratic_curvature_has_its_l2_lipschitz_estimate ν
  have hBr (i j : Fin 4) :
      Tendsto (fun n => Q (b n) i j) atTop (𝓝 (Q a i j)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n => ‖b n - a‖) atTop (𝓝 0) := by
      have hp (i : Fin 4) : Tendsto (fun n => ‖b n i - a i‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp ((tendsto_pi_nhds.1 hab) i)
      have hlim : Tendsto (fun n => ∑ i : Fin 4, ‖b n i - a i‖) atTop (𝓝 0) := by
        simpa only [Finset.sum_const_zero] using
          tendsto_finsetSum (Finset.univ : Finset (Fin 4)) (fun i _ => hp i)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
      apply (pi_norm_le_iff_of_nonneg (by positivity :
        0 ≤ ∑ i : Fin 4, ‖b n i - a i‖)).2
      intro i
      change ‖b n i - a i‖ ≤ ∑ j : Fin 4, ‖b n j - a j‖
      exact Finset.single_le_sum (fun j _ => norm_nonneg (b n j - a j)) (Finset.mem_univ i)
    have hBN : Tendsto (fun n => ‖b n‖) atTop (𝓝 ‖a‖) :=
      ((continuous_norm (E := Fin 4 → Lp V 4 ν)).tendsto a).comp hab
    have h1 : Tendsto (fun n => ‖bracket‖ * (‖b n‖ + ‖a‖) * ‖b n - a‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_const_nhds (x := ‖bracket‖)).mul (hBN.add
          (tendsto_const_nhds (x := ‖a‖)))).mul h0
    have hNonneg (n : ℕ) : 0 ≤ ‖(Q (b n) i j - Q a i j : Lp V 2 ν)‖ := by
      positivity
    have hSlot (n : ℕ) : ‖(Q (b n) i j - Q a i j : Lp V 2 ν)‖ ≤ ‖Q (b n) - Q a‖ := by
      let d : Fin 4 → Fin 4 → Lp V 2 ν := Q (b n) - Q a
      change ‖d i j‖ ≤ ‖d‖
      exact (norm_le_pi_norm (d i) j).trans (norm_le_pi_norm d i)
    have hUpper (n : ℕ) : ‖(Q (b n) i j - Q a i j : Lp V 2 ν)‖ ≤
        ‖bracket‖ * (‖b n‖ + ‖a‖) * ‖b n - a‖ :=
      (hSlot n).trans (hLip (b n) a)
    exact squeeze_zero hNonneg hUpper h1
  intro i j
  let U (n : ℕ) : Lp V 2 ν := d n i j - d n j i + Q (b n) i j
  let z : Lp V 2 ν := w i j - w j i + Q a i j
  have hU : Tendsto U atTop (𝓝 z) := ((hwd i j).sub (hwd j i)).add (hBr i j)
  have hAE (n : ℕ) : (fun x => U n x) =ᵐ[ν] Fs n i j := by
    have hDa : (fun x => d n i j x) =ᵐ[ν] D n i j := ((hJ i j).2.1 n).coeFn_toLp
    have hDb : (fun x => d n j i x) =ᵐ[ν] D n j i := ((hJ j i).2.1 n).coeFn_toLp
    have hBa : (fun x => b n i x) =ᵐ[ν] B n i := ((hA i).2.1 n).coeFn_toLp
    have hBb : (fun x => b n j x) =ᵐ[ν] B n j := ((hA j).2.1 n).coeFn_toLp
    filter_upwards [Lp.coeFn_add (d n i j - d n j i) (Q (b n) i j),
      Lp.coeFn_sub (d n i j) (d n j i), hDa, hDb, hBa, hBb, hQ (b n) i j]
      with x hAdd hSub ha hb hbi hbj hq
    change U n x = D n i j x - D n j i x + bracket (B n i x) (B n j x)
    simpa only [Pi.add_apply,Pi.sub_apply,hSub,ha,hb,hq,hbi,hbj] using hAdd
  have hz : (fun x => z x) =ᵐ[ν] F i j := by
    have hDa : (fun x => w i j x) =ᵐ[ν] J i j := (hJ i j).1.coeFn_toLp
    have hDb : (fun x => w j i x) =ᵐ[ν] J j i := (hJ j i).1.coeFn_toLp
    have hBa : (fun x => a i x) =ᵐ[ν] A i := (hA i).1.coeFn_toLp
    have hBb : (fun x => a j x) =ᵐ[ν] A j := (hA j).1.coeFn_toLp
    filter_upwards [Lp.coeFn_add (w i j - w j i) (Q a i j),
      Lp.coeFn_sub (w i j) (w j i), hDa, hDb, hBa, hBb, hQ a i j]
      with x hAdd hSub ha hb hbi hbj hq
    change z x = J i j x - J j i x + bracket (A i x) (A j x)
    simpa only [Pi.add_apply,Pi.sub_apply,hSub,ha,hb,hq,hbi,hbj] using hAdd
  obtain ⟨hFn,hF,hLim⟩ := strong_eLpNorm_zero_of_tendsto_same_Lp_rows U z
    (fun n => Fs n i j) (F i j) hAE hz hU
  exact ⟨hF,hFn,hLim⟩

open scoped InnerProductSpace Matrix
local notation "nativeObservedEnergyDensity" => _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.nativeObservedEnergyDensity
local notation "metricTwoSquare" => _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare
local notation "MetricField" => _root_.KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.MetricField
open private continuous_on_compact_memLp_top continuous_inverse_on_actual_compact from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
open private l2_norm_product_bound from
  KnotHolonomy.ProofExecution20261113.OriginalMovingPlateauRetainsItsActualStrongCurvatureMass

local instance b2868_holderTwoTwoOne : ENNReal.HolderTriple 2 2 1 := ⟨by
  change (((2 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0) : ℝ≥0∞)⁻¹) = ((1 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (1 : ℝ≥0) ≠ 0)]
  norm_cast
  norm_num⟩

private def NativeL1Pair (ν : Measure E4) (f : ℕ → E4 → ℝ) (g : E4 → ℝ) : Prop :=
  (∀ n, Integrable (f n) ν) ∧ Integrable g ν ∧
    Tendsto (fun n => ∫ x, |f n x - g x| ∂ν) atTop (𝓝 0)

private theorem actual_inner_rows_are_integrable {ν : Measure E4} {u v : E4 → V}
    (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    Integrable (fun x => inner ℝ (u x) (v x)) ν :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hu hv)

private theorem actual_strong_native_curvature_inner_errors_vanish {ν : Measure E4}
    (u v : ℕ → E4 → V) (U W : E4 → V)
    (hu : ∀ n, MemLp (u n) 2 ν) (hv : ∀ n, MemLp (v n) 2 ν)
    (hU : MemLp U 2 ν) (hW : MemLp W 2 ν)
    (hlu : Tendsto (fun n => eLpNorm (fun x => u n x - U x) 2 ν) atTop (𝓝 0))
    (hlv : Tendsto (fun n => eLpNorm (fun x => v n x - W x) 2 ν) atTop (𝓝 0)) :
    NativeL1Pair ν (fun n x => inner ℝ (u n x) (v n x)) (fun x => inner ℝ (U x) (W x)) := by
  refine ⟨fun n => actual_inner_rows_are_integrable (hu n) (hv n),
    actual_inner_rows_are_integrable hU hW, ?_⟩
  let U₀ : Lp V 2 ν := hU.toLp U
  let W₀ : Lp V 2 ν := hW.toLp W
  let a (n : ℕ) : Lp V 2 ν := (hu n).toLp (u n)
  let b (n : ℕ) : Lp V 2 ν := (hv n).toLp (v n)
  have hA : Tendsto a atTop (𝓝 U₀) := strong_rows_toLp_of_eLpNorm_zero u U hu hU hlu
  have hB : Tendsto b atTop (𝓝 W₀) := strong_rows_toLp_of_eLpNorm_zero v W hv hW hlv
  have hAd : Tendsto (fun n => ‖a n - U₀‖) atTop (𝓝 0) := by
    exact tendsto_iff_norm_sub_tendsto_zero.mp hA
  have hBd : Tendsto (fun n => ‖b n - W₀‖) atTop (𝓝 0) := by
    exact tendsto_iff_norm_sub_tendsto_zero.mp hB
  have hBn : Tendsto (fun n => ‖b n‖) atTop (𝓝 ‖W₀‖) :=
    ((continuous_norm (E := Lp V 2 ν)).tendsto W₀).comp hB
  have hBound : Tendsto (fun n => ‖a n - U₀‖ * ‖b n‖ + ‖U₀‖ * ‖b n - W₀‖) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero,add_zero] using
      (hAd.mul hBn).add ((tendsto_const_nhds (x := ‖U₀‖)).mul hBd)
  refine squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) (fun n => ?_) hBound
  have hDiffU : MemLp (fun x => u n x - U x) 2 ν := (hu n).sub hU
  have hDiffW : MemLp (fun x => v n x - W x) 2 ν := (hv n).sub hW
  have hP : Integrable (fun x => ‖u n x - U x‖ * ‖v n x‖) ν :=
    hDiffU.norm.integrable_mul (hv n).norm
  have hQ : Integrable (fun x => ‖U x‖ * ‖v n x - W x‖) ν :=
    hU.norm.integrable_mul hDiffW.norm
  have hFun :
      ((fun x : E4 => inner ℝ (u n x) (v n x)) - (fun x : E4 => inner ℝ (U x) (W x))) =
        (fun x : E4 => inner ℝ (u n x) (v n x) - inner ℝ (U x) (W x)) := by
    funext x
    rfl
  have hInnerDiff : Integrable (fun x => inner ℝ (u n x) (v n x) - inner ℝ (U x) (W x)) ν := by
    rw [←hFun]
    exact (actual_inner_rows_are_integrable (hu n) (hv n)).sub (actual_inner_rows_are_integrable hU hW)
  have hErr : Integrable (fun x => |inner ℝ (u n x) (v n x) - inner ℝ (U x) (W x)|) ν := by
    simpa only [Real.norm_eq_abs] using hInnerDiff.norm
  have hbP := l2_norm_product_bound (fun x => u n x - U x) (v n) hDiffU (hv n)
  have hbQ := l2_norm_product_bound U (fun x => v n x - W x) hU hDiffW
  have hdU : hDiffU.toLp (fun x => u n x - U x) = a n - U₀ := (hu n).toLp_sub hU
  have hdW : hDiffW.toLp (fun x => v n x - W x) = b n - W₀ := (hv n).toLp_sub hW
  calc
    _ ≤ ∫ x, ‖u n x - U x‖ * ‖v n x‖ + ‖U x‖ * ‖v n x - W x‖ ∂ν := by
      apply integral_mono hErr (hP.add hQ)
      intro x
      have hDec : inner ℝ (u n x) (v n x) - inner ℝ (U x) (W x) =
          inner ℝ (u n x - U x) (v n x) + inner ℝ (U x) (v n x - W x) := by
        rw [inner_sub_left,inner_sub_right]; ring
      change |inner ℝ (u n x) (v n x) - inner ℝ (U x) (W x)| ≤
        ‖u n x - U x‖ * ‖v n x‖ + ‖U x‖ * ‖v n x - W x‖
      rw [hDec]
      exact (abs_add_le _ _).trans (add_le_add
        (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (u n x - U x) (v n x))
        (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (U x) (v n x - W x)))
    _ = (∫ x, ‖u n x - U x‖ * ‖v n x‖ ∂ν) + (∫ x, ‖U x‖ * ‖v n x - W x‖ ∂ν) :=
      integral_add hP hQ
    _ ≤ _ := by
      rw [hdU] at hbP
      rw [hdW] at hbQ
      exact add_le_add hbP hbQ

private theorem nativeL1Pair_add {ν : Measure E4} {f h : ℕ → E4 → ℝ} {g k : E4 → ℝ}
    (hf : NativeL1Pair ν f g) (hh : NativeL1Pair ν h k) :
    NativeL1Pair ν (fun n x => f n x + h n x) (fun x => g x + k x) := by
  have hsv (n : ℕ) := (hf.1 n).add (hh.1 n)
  have hv := hf.2.1.add hh.2.1
  refine ⟨hsv,hv,?_⟩
  have hL : Tendsto (fun n => (∫ x, |f n x - g x| ∂ν) + ∫ x, |h n x - k x| ∂ν)
      atTop (𝓝 0) := by simpa only [add_zero] using hf.2.2.add hh.2.2
  refine squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _)) (fun n => ?_) hL
  have h1 : Integrable (fun x => |f n x - g x|) ν := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply,Pi.add_apply] using ((hf.1 n).sub hf.2.1).norm
  have h2 : Integrable (fun x => |h n x - k x|) ν := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply,Pi.add_apply] using ((hh.1 n).sub hh.2.1).norm
  rw [← integral_add h1 h2]
  have h0 : Integrable (fun x => |(f n x + h n x) - (g x + k x)|) ν := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply,Pi.add_apply] using ((hsv n).sub hv).norm
  apply integral_mono h0 (h1.add h2)
  intro x
  change |(f n x + h n x) - (g x + k x)| ≤ |f n x - g x| + |h n x - k x|
  rw [show (f n x + h n x) - (g x + k x) = (f n x - g x) + (h n x - k x) by ring]
  exact abs_add_le _ _

private theorem nativeL1Pair_mul_bounded {ν : Measure E4}
    {f : ℕ → E4 → ℝ} {g b : E4 → ℝ} (hf : NativeL1Pair ν f g)
    (hb : MemLp b ⊤ ν) (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ᵐ x ∂ν, |b x| ≤ C) :
    NativeL1Pair ν (fun n x => b x * f n x) (fun x => b x * g x) := by
  have hFn (n : ℕ) : Integrable (fun x => b x * f n x) ν := (hf.1 n).mul_of_top_right hb
  have hG : Integrable (fun x => b x * g x) ν := hf.2.1.mul_of_top_right hb
  refine ⟨hFn,hG,?_⟩
  have hT : Tendsto (fun n => C * (∫ x, |f n x - g x| ∂ν)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hf.2.2
  refine squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) (fun n => ?_) hT
  have hIn : Integrable (fun x => |f n x - g x|) ν := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply,Pi.add_apply] using ((hf.1 n).sub hf.2.1).norm
  have hIn' : Integrable (fun x => |b x * f n x - b x * g x|) ν := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply,Pi.add_apply] using ((hFn n).sub hG).norm
  rw [← integral_const_mul]
  apply integral_mono_ae hIn' (hIn.const_mul C)
  filter_upwards [hbound] with x hx
  change |b x * f n x - b x * g x| ≤ C * |f n x - g x|
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

private theorem nativeL1Pair_zero {ν : Measure E4} :
    NativeL1Pair ν (fun _ _ => 0) (fun _ => 0) := by
  simp [NativeL1Pair]

private theorem nativeL1Pair_sum {ι : Type*} (s : Finset ι) {ν : Measure E4}
    (f : ι → ℕ → E4 → ℝ) (g : ι → E4 → ℝ)
    (h : ∀ i ∈ s, NativeL1Pair ν (f i) (g i)) :
    NativeL1Pair ν (fun n x => ∑ i ∈ s, f i n x) (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (nativeL1Pair_zero (ν := ν))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using nativeL1Pair_add
      (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem nativeL1Pair_sqrt_square {ν : Measure E4} {f : ℕ → E4 → ℝ} {g : E4 → ℝ}
    (h : NativeL1Pair ν f g) :
    NativeL1Pair ν (fun n x => (Real.sqrt (f n x)) ^ 2) (fun x => (Real.sqrt (g x)) ^ 2) := by
  have hSq (t : ℝ) : (Real.sqrt t)^2 = max t 0 := by
    by_cases ht : 0 ≤ t
    · rw [Real.sq_sqrt ht, max_eq_left ht]
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge ht), max_eq_right (le_of_not_ge ht)]
      norm_num
  have hmax (u v : ℝ) : |max u 0 - max v 0| ≤ |u-v| := by
    rcases le_total 0 u with hu|hu <;> rcases le_total 0 v with hv|hv
    · rw [max_eq_left hu,max_eq_left hv]
    · rw [max_eq_left hu,max_eq_right hv,sub_zero,abs_of_nonneg hu,abs_of_nonneg (by linarith : 0 ≤ u-v)]
      linarith
    · rw [max_eq_right hu,max_eq_left hv,zero_sub,abs_neg,abs_of_nonneg hv,abs_of_nonpos (by linarith : u-v ≤ 0)]
      linarith
    · rw [max_eq_right hu,max_eq_right hv,sub_self,abs_zero]
      exact abs_nonneg _
  have hFn (n : ℕ) : Integrable (fun x => (Real.sqrt (f n x)) ^ 2) ν := by
    simp only [hSq]
    exact (h.1 n).sup (integrable_zero E4 ℝ ν)
  have hG : Integrable (fun x => (Real.sqrt (g x)) ^ 2) ν := by
    simp only [hSq]
    exact h.2.1.sup (integrable_zero E4 ℝ ν)
  refine ⟨hFn,hG,?_⟩
  refine squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) (fun n => ?_) h.2.2
  have hL : Integrable (fun x => |(Real.sqrt (f n x)) ^ 2 - (Real.sqrt (g x)) ^ 2|) ν := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply,Pi.add_apply] using ((hFn n).sub hG).norm
  have hR : Integrable (fun x => |f n x - g x|) ν := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply,Pi.add_apply] using ((h.1 n).sub h.2.1).norm
  exact integral_mono hL hR (fun x => by simpa only [hSq] using hmax (f n x) (g x))

private theorem nativeL1Pair_mul_continuousOn_original_compact {K W : Set E4} {b : E4 → ℝ}
    {f : ℕ → E4 → ℝ} {g : E4 → ℝ} (hK : IsCompact K) (hW : MeasurableSet W) (hWK : W ⊆ K)
    (hb : ContinuousOn b K) (h : NativeL1Pair (volume.restrict W) f g) :
    NativeL1Pair (volume.restrict W) (fun n x => b x * f n x) (fun x => b x * g x) := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hb
  apply nativeL1Pair_mul_bounded h ((continuous_on_compact_memLp_top hK hb).mono_measure
    (Measure.restrict_mono hWK le_rfl)) (max C 0) (le_max_right _ _)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hW] with x hx
  exact (show |b x| ≤ C by simpa only [Real.norm_eq_abs] using hC x (hWK hx)).trans (le_max_left _ _)

local notation "matrixRead" => _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead
local notation "orderedNativeLogWedgeDensity" => _root_.KnotHolonomy.ProofExecution20261113.OriginalLogShellMetricHasItsActualSelfDualEnergySplit.orderedNativeLogWedgeDensity
local notation "originalWeakLogSignedCoordinateDensity" => _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalLogNeckHasItsActualSignedMassDefectVariation.originalWeakLogSignedCoordinateDensity

private abbrev NativeCurvatureRows := Fin 4 → Fin 4 → E4 → V
private def NativeStrongCurvaturePair (ν : Measure E4) (f : ℕ → NativeCurvatureRows)
    (F : NativeCurvatureRows) : Prop :=
  ∀ i j, MemLp (F i j) 2 ν ∧ (∀ n, MemLp (f n i j) 2 ν) ∧
    Tendsto (fun n => eLpNorm (fun x => f n i j x - F i j x) 2 ν) atTop (𝓝 0)

private theorem actual_same_native_strong_curvature_inner_slot {ν : Measure E4}
    {f : ℕ → NativeCurvatureRows} {F : NativeCurvatureRows}
    (h : NativeStrongCurvaturePair ν f F) (i j k l : Fin 4) :
    NativeL1Pair ν (fun n x => inner ℝ (f n i j x) (f n k l x))
      (fun x => inner ℝ (F i j x) (F k l x)) :=
  actual_strong_native_curvature_inner_errors_vanish (fun n => f n i j) (fun n => f n k l)
    (F i j) (F k l) (h i j).2.1 (h k l).2.1 (h i j).1 (h k l).1 (h i j).2.2 (h k l).2.2

private theorem actual_same_fixed_positive_metric_curvature_mass_l1 {K W : Set E4}
    (g : MetricField) (hK : IsCompact K) (hW : MeasurableSet W) (hWK : W ⊆ K)
    (hG : ∀ i j, ContinuousOn (fun x => g x i j) K) (hPos : ∀ x ∈ K, (g x).PosDef)
    (f : ℕ → NativeCurvatureRows) (F : NativeCurvatureRows)
    (h : NativeStrongCurvaturePair (volume.restrict W) f F) :
    NativeL1Pair (volume.restrict W)
      (fun n x => Real.sqrt ((g x).det) * (Real.sqrt (metricTwoSquare (g x)⁻¹ (fun i j => f n i j x)))^2)
      (fun x => Real.sqrt ((g x).det) * (Real.sqrt (metricTwoSquare (g x)⁻¹ (fun i j => F i j x)))^2) := by
  let ν : Measure E4 := volume.restrict W
  have hGram : ContinuousOn g K := continuousOn_pi.2 fun i => continuousOn_pi.2 (hG i)
  have hInv := continuous_inverse_on_actual_compact hGram hPos
  have hEntry (i j : Fin 4) : ContinuousOn (fun x => ((g x)⁻¹) i j) K :=
    (continuous_id.matrix_elem i j).comp_continuousOn' hInv
  have hWt : ContinuousOn (fun x => Real.sqrt (g x).det) K :=
    Real.continuous_sqrt.comp_continuousOn' (continuous_id.matrix_det.comp_continuousOn' hGram)
  let k (i j k l : Fin 4) (x : E4) := ((g x)⁻¹) i k * ((g x)⁻¹) j l
  let fn (i j k' l : Fin 4) (n : ℕ) (x : E4) :=
    k i j k' l x * inner ℝ (f n i j x) (f n k' l x)
  let fm (i j k' l : Fin 4) (x : E4) := k i j k' l x * inner ℝ (F i j x) (F k' l x)
  have hTerm (i j k' l : Fin 4) : NativeL1Pair ν (fn i j k' l) (fm i j k' l) :=
    nativeL1Pair_mul_continuousOn_original_compact hK hW hWK ((hEntry i k').mul (hEntry j l))
      (actual_same_native_strong_curvature_inner_slot h i j k' l)
  have hSum : NativeL1Pair ν (fun n x => ∑ i, ∑ j, ∑ k', ∑ l, fn i j k' l n x)
      (fun x => ∑ i, ∑ j, ∑ k', ∑ l, fm i j k' l x) :=
    nativeL1Pair_sum Finset.univ _ _ fun i _ =>
      nativeL1Pair_sum Finset.univ _ _ fun j _ =>
        nativeL1Pair_sum Finset.univ _ _ fun k' _ =>
          nativeL1Pair_sum Finset.univ _ _ fun l _ => hTerm i j k' l
  have hSquare := nativeL1Pair_mul_continuousOn_original_compact hK hW hWK
    (b := fun _ : E4 => (1/2 : ℝ)) continuousOn_const hSum
  have hMetric := nativeL1Pair_mul_continuousOn_original_compact hK hW hWK hWt
    (nativeL1Pair_sqrt_square hSquare)
  exact hMetric

private theorem actual_signed_pair_native_trace_is_negative_twice_inner (u v : V) :
    (Matrix.trace (matrixRead u * matrixRead v)).re = -2 * inner ℝ u v := by
  let L := AdjointModelIdentification.modelIdentification.val
  have h := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.inner_eq_neg_half_trace
    (L u) (L v)
  rw [L.inner_map_map] at h
  change inner ℝ u v = -(1/2 : ℝ) *
    (Matrix.trace (KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toMatrix (L u) *
      KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toMatrix (L v))).re at h
  simp only [L,AdjointModelIdentification.modelIdentification_full_value] at h
  change (Matrix.trace (KnotHolonomy.FullContracts20261013.ASDAdjoint.modelMatrix u *
     KnotHolonomy.FullContracts20261013.ASDAdjoint.modelMatrix v)).re = -2 * inner ℝ u v
  linarith

private theorem actual_signed_native_wedge_weighted_formula (F : Fin 4 → Fin 4 → V) :
    4 * Real.pi^2 * orderedNativeLogWedgeDensity F =
      (-2 : ℝ) * inner ℝ (F 0 1) (F 2 3) + 2 * inner ℝ (F 0 2) (F 1 3) +
        (-2 : ℝ) * inner ℝ (F 0 3) (F 1 2) := by
  unfold _root_.KnotHolonomy.ProofExecution20261113.OriginalLogShellMetricHasItsActualSelfDualEnergySplit.orderedNativeLogWedgeDensity
  rw [Matrix.trace_add,Matrix.trace_sub,Complex.add_re,Complex.sub_re,
    actual_signed_pair_native_trace_is_negative_twice_inner,
    actual_signed_pair_native_trace_is_negative_twice_inner,
    actual_signed_pair_native_trace_is_negative_twice_inner]
  field_simp [Real.pi_ne_zero]
  <;> ring

private theorem actual_same_signed_native_wedge_curvature_mass_l1 {K W : Set E4}
    (hK : IsCompact K) (hW : MeasurableSet W) (hWK : W ⊆ K)
    (f : ℕ → NativeCurvatureRows) (F : NativeCurvatureRows)
    (h : NativeStrongCurvaturePair (volume.restrict W) f F) :
    NativeL1Pair (volume.restrict W)
      (fun n x => 4 * Real.pi^2 * orderedNativeLogWedgeDensity (fun i j => f n i j x))
      (fun x => 4 * Real.pi^2 * orderedNativeLogWedgeDensity (fun i j => F i j x)) := by
  simp_rw [actual_signed_native_wedge_weighted_formula]
  exact nativeL1Pair_add
    (nativeL1Pair_add
      (nativeL1Pair_mul_continuousOn_original_compact hK hW hWK
        (b := fun _ : E4 => (-2 : ℝ)) continuousOn_const (actual_same_native_strong_curvature_inner_slot h 0 1 2 3))
      (nativeL1Pair_mul_continuousOn_original_compact hK hW hWK
        (b := fun _ : E4 => (2 : ℝ)) continuousOn_const (actual_same_native_strong_curvature_inner_slot h 0 2 1 3)))
    (nativeL1Pair_mul_continuousOn_original_compact hK hW hWK
      (b := fun _ : E4 => (-2 : ℝ)) continuousOn_const (actual_same_native_strong_curvature_inner_slot h 0 3 1 2))

private theorem nativeL1Pair_uniform_over_all_actual_portions {ν : Measure E4}
    {f : ℕ → E4 → ℝ} {g : E4 → ℝ} (h : NativeL1Pair ν f g) (n : ℕ) (Z : Set E4) :
    |(∫ x in Z, f n x ∂ν) - ∫ x in Z, g x ∂ν| ≤ ∫ x, |f n x - g x| ∂ν := by
  have hInt : Integrable (fun x => |f n x - g x|) ν := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply,Pi.add_apply] using ((h.1 n).sub h.2.1).norm
  rw [← integral_sub (h.1 n).integrableOn h.2.1.integrableOn]
  calc
    _ ≤ ∫ x in Z, |f n x - g x| ∂ν := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := ν.restrict Z) (fun x => f n x - g x))
    _ ≤ _ := setIntegral_le_integral hInt (Eventually.of_forall fun _ => abs_nonneg _)

private theorem nativeL1Pair_two_actual_errors_sum {ν : Measure E4}
    {f h : ℕ → E4 → ℝ} {g k : E4 → ℝ}
    (hf : NativeL1Pair ν f g) (hh : NativeL1Pair ν h k) :
    (∀ n, (∫ x, |f n x-g x| + |h n x-k x| ∂ν) =
      (∫ x, |f n x-g x| ∂ν) + (∫ x, |h n x-k x| ∂ν)) ∧
    Tendsto (fun n => ∫ x, |f n x-g x| + |h n x-k x| ∂ν) atTop (𝓝 0) := by
  have hEq (n : ℕ) : (∫ x, |f n x-g x| + |h n x-k x| ∂ν) =
      (∫ x, |f n x-g x| ∂ν) + (∫ x, |h n x-k x| ∂ν) := by
    apply integral_add
    · simpa only [Real.norm_eq_abs,Pi.sub_apply,Pi.add_apply] using ((hf.1 n).sub hf.2.1).norm
    · simpa only [Real.norm_eq_abs,Pi.sub_apply,Pi.add_apply] using ((hh.1 n).sub hh.2.1).norm
  refine ⟨hEq, ?_⟩
  simp only [hEq]
  simpa only [add_zero] using hf.2.2.add hh.2.2

def ExpectedSameOriginalPhysicalWeakBallSmoothCurvatureAndMassApproximation : Prop :=
  ∀ (K O : Set E4) (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
      (c : E4) (r : ℝ) (g : MetricField),
    let W := Metric.ball c r
    let μ := (volume : Measure E4).restrict W
    let F := fun i j x => curvatureRow (fun a => A a x) (fun a b => J a b x) i j
    let raw := nativeObservedEnergyDensity g A J
    let signed := fun x => (4 * Real.pi ^ 2) * originalWeakLogSignedCoordinateDensity A J x
    IsCompact K → IsOpen O → O ⊆ K → 0 < r → W ⊆ O →
    Measurable g → (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K) →
    (∀ x ∈ K, (g x).PosDef) → OriginalNativeAffineWeakRows K O A J →
    ∃ B : ℕ → Fin 4 → E4 → V,
      let D := fun n j i x => fderiv ℝ (B n i) x (S4StereographicMetric.basis j)
      let Fₙ := fun n i j x => curvatureRow (fun a => B n a x) (fun a b => D n a b x) i j
      let rawₙ := fun n => nativeObservedEnergyDensity g (B n) (D n)
      let signedₙ := fun n x =>
        (4 * Real.pi ^ 2) * originalWeakLogSignedCoordinateDensity (B n) (D n) x
      let error := fun n => ∫ x, |rawₙ n x - raw x| + |signedₙ n x - signed x| ∂μ
      (∀ n i, ContDiff ℝ ∞ (B n i) ∧ HasCompactSupport (B n i)) ∧
      (∀ i, MemLp (A i) 4 μ ∧ (∀ n, MemLp (B n i) 4 μ) ∧
        Tendsto (fun n => eLpNorm (fun x => B n i x - A i x) 4 μ) atTop (𝓝 0)) ∧
      (∀ j i, MemLp (J j i) 2 μ ∧ (∀ n, MemLp (D n j i) 2 μ) ∧
        Tendsto (fun n => eLpNorm (fun x => D n j i x - J j i x) 2 μ) atTop (𝓝 0)) ∧
      (∀ i j, MemLp (F i j) 2 μ ∧ (∀ n, MemLp (Fₙ n i j) 2 μ) ∧
        Tendsto (fun n => eLpNorm (fun x => Fₙ n i j x - F i j x) 2 μ) atTop (𝓝 0)) ∧
      Integrable raw μ ∧ Integrable signed μ ∧
      (∀ n, Integrable (rawₙ n) μ ∧ Integrable (signedₙ n) μ) ∧
      Tendsto error atTop (𝓝 0) ∧
      ∀ (n : ℕ) (Z : Set E4), MeasurableSet Z → Z ⊆ W →
        |(∫ x in Z, rawₙ n x) - ∫ x in Z, raw x| +
          |(∫ x in Z, signedₙ n x) - ∫ x in Z, signed x| ≤ error n

theorem the_same_original_physical_weak_ball_has_smooth_curvature_and_uniform_mass_approximation :
    ExpectedSameOriginalPhysicalWeakBallSmoothCurvatureAndMassApproximation := by
  intro K O A J c r g W μ F raw signed hK hO hOK hr hWO _hGMeas hG hPos hWeak
  obtain ⟨B,hSmooth,hA,hJ⟩ :=
    actual_original_physical_affine_weak_rows_have_one_smooth_critical_approximation
      K O A J c r hK hO hOK hr hWO hWeak
  let D := fun n j i x => Dx (B n i) j x
  let Fs := fun n i j x => curvatureRow (fun a => B n a x) (fun a b => D n a b x) i j
  let raws := fun n => nativeObservedEnergyDensity g (B n) (D n)
  let signeds := fun n x => (4 * Real.pi^2) * originalWeakLogSignedCoordinateDensity (B n) (D n) x
  have hF : NativeStrongCurvaturePair μ Fs F :=
    actual_same_native_curvature_rows_converge_from_critical_rows μ A J B D hA hJ
  have hWK : W ⊆ K := hWO.trans hOK
  have hW : MeasurableSet W := Metric.isOpen_ball.measurableSet
  have hRaw : NativeL1Pair μ raws raw :=
    actual_same_fixed_positive_metric_curvature_mass_l1 g hK hW hWK hG hPos Fs F hF
  have hSign : NativeL1Pair μ signeds signed :=
    actual_same_signed_native_wedge_curvature_mass_l1 hK hW hWK Fs F hF
  have hErr := nativeL1Pair_two_actual_errors_sum hRaw hSign
  refine ⟨B,hSmooth,hA,hJ,hF,hRaw.2.1,hSign.2.1,fun n => ⟨hRaw.1 n,hSign.1 n⟩,hErr.2,?_⟩
  intro n Z _hZ hZW
  have hrawZ := nativeL1Pair_uniform_over_all_actual_portions hRaw n Z
  have hsignZ := nativeL1Pair_uniform_over_all_actual_portions hSign n Z
  have hMeas : μ.restrict Z = (volume : Measure E4).restrict Z :=
    Measure.restrict_restrict_of_subset hZW
  change |(∫ x in Z, raws n x ∂μ) - ∫ x in Z, raw x ∂μ| ≤ _ at hrawZ
  change |(∫ x in Z, signeds n x ∂μ) - ∫ x in Z, signed x ∂μ| ≤ _ at hsignZ
  change |(∫ x, raws n x ∂μ.restrict Z) - ∫ x, raw x ∂μ.restrict Z| ≤ _ at hrawZ
  change |(∫ x, signeds n x ∂μ.restrict Z) - ∫ x, signed x ∂μ.restrict Z| ≤ _ at hsignZ
  rw [hMeas] at hrawZ hsignZ
  have hSum := add_le_add hrawZ hsignZ
  exact hSum.trans_eq (hErr.1 n).symm

end KnotHolonomy.ProofExecution20261113.OriginalAffineWeakPhysicalBallHasItsSameSmoothCurvatureAndUniformMassRead
