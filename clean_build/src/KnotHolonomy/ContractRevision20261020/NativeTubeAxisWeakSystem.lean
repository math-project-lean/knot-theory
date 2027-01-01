import KnotHolonomy.ContractRevision20261020.NativeTubeAxisBoundary
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Removal of the actual three-dimensional tube axis for a finite first-order
weak system.  The source is the original R3 = Fin 3 → ℝ, with its actual
norm and Lebesgue measure.  No L2 bound on the individual derivatives is
assumed: only the original coefficients and the whole system source are
locally L2.  This is the removal step needed before elliptic regularity of
the SAME lifted native extended Hessian.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development.SphereIntegration

/-- The literal tube axis, not a substitute codimension-two set. -/
theorem nativeTubeAxis_measure_zero :
    volume {z : R3 | tubeBaseNormalCoordinates z = 0} = 0 := by
  let L := tubeBaseNormalCoordinates.toLinearMap
  have hL : L ≠ 0 := by
    intro h
    have hz := congrArg (fun A : R3 →ₗ[ℝ] E2 =>
      A (Pi.single (1 : Fin 3) (1 : ℝ)) (0 : Fin 2)) h
    have hb : (1 : ℝ) = 0 := by
      simpa [L, tubeBaseNormalCoordinates_apply] using hz
    exact one_ne_zero hb
  have hk : LinearMap.ker L ≠ ⊤ := fun h => hL (LinearMap.ker_eq_top.mp h)
  exact Measure.addHaar_submodule volume (LinearMap.ker L) hk

theorem nativeTubeNormal_ne_zero_ae :
    ∀ᵐ z : R3, tubeBaseNormalCoordinates z ≠ 0 := by
  apply ae_iff.mpr
  simpa only [not_not] using nativeTubeAxis_measure_zero

/-- Local L2 on the actual tube coordinates, retaining their original
Lebesgue measure rather than identifying their norm with EuclideanSpace. -/
def nativeTubeLocallyL2 (U : Set R3) (f : R3 → ℝ) : Prop :=
  ∀ C : Set R3, IsCompact C → C ⊆ U → MemLp f 2 (volume.restrict C)

theorem nativeTubeLocalL2_testPairing_integrable
    (U : Set R3) (f : R3 → ℝ) (hf : nativeTubeLocallyL2 U f)
    (C : Set R3) (hC : IsCompact C) (hCU : C ⊆ U)
    (test : R3 → ℝ) (htest : ContinuousOn test C)
    (hsupport : ∀ z, z ∉ C → test z = 0) :
    Integrable (fun z => f z * test z) := by
  letI : IsFiniteMeasure ((volume : Measure R3).restrict C) :=
    isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  have hfC : IntegrableOn f C volume :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hf C hC hCU)
  apply (hfC.mul_continuousOn htest hC).integrable_of_forall_notMem_eq_zero
  intro z hz
  rw [hsupport z hz, mul_zero]

theorem nativeTubeAxisCutoff_test_support
    (r : ℝ) (hr : 0 < r) (test : R3 → ℝ) :
    tsupport (fun z => nativeTubeAxisCutoff r z * test z) ⊆
      {z | tubeBaseNormalCoordinates z ≠ 0} := by
  have hsub : tsupport (fun z => nativeTubeAxisCutoff r z * test z) ⊆
      {z | r ≤ ‖tubeBaseNormalCoordinates z‖} := by
    change closure (support (fun z => nativeTubeAxisCutoff r z * test z)) ⊆ _
    apply closure_minimal _ (isClosed_le continuous_const
      tubeBaseNormalCoordinates.continuous.norm)
    intro z hz
    by_contra hn
    have hc := nativeTubeAxisCutoff_zero r hr z (le_of_lt (lt_of_not_ge hn))
    exact hz (by simp only [hc, zero_mul])
  intro z hz hn
  have h := hsub hz
  change r ≤ ‖tubeBaseNormalCoordinates z‖ at h
  rw [hn, norm_zero] at h
  exact hr.not_ge h

theorem nativeTubeAxisCutoff_integral_tendsto
    (h : R3 → ℝ) (hh : Integrable h)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, nativeTubeAxisCutoff (r n) z * h z)
      atTop (𝓝 (∫ z, h z)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => ‖h z‖)
  · intro n
    exact (nativeTubeAxisCutoff_contDiff (r n)).continuous.aestronglyMeasurable.mul
      hh.aestronglyMeasurable
  · exact hh.norm
  · intro n
    exact Eventually.of_forall (fun z => by
      obtain ⟨hc0, hc1⟩ := nativeTubeAxisCutoff_bounds (r n) z
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hc0]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 (norm_nonneg (h z)))
  · filter_upwards [nativeTubeNormal_ne_zero_ae] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [nativeTubeAxisCutoff_eventually_one r hr hlim z hz] with n hn
    simp only [hn, one_mul]

/-- The SAME finite first-order system extends across the original
three-dimensional tube axis.  Crucially, the individual directional
derivatives are not assumed to be L2, or even to exist as functions.
This applies directly to a row of the lifted native Hessian's maximal
weak equation once its actual coordinate coefficients are identified. -/
theorem nativeTubeAxis_weakSystem_extension
    {ι : Type*} [Fintype ι]
    (U : Set R3) (f : ι → R3 → ℝ) (v : ι → R3) (g : R3 → ℝ)
    (hf : ∀ i, nativeTubeLocallyL2 U (f i)) (hg : nativeTubeLocallyL2 U g)
    (hweak : ∀ (test : R3 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U ∩ {z | tubeBaseNormalCoordinates z ≠ 0} →
      (∑ i, -(∫ z, f i z * fderiv ℝ test z (v i))) = ∫ z, g z * test z)
    (test : R3 → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupp : HasCompactSupport test) (hsub : tsupport test ⊆ U) :
    (∑ i, -(∫ z, f i z * fderiv ℝ test z (v i))) = ∫ z, g z * test z := by
  classical
  let r : ℕ → ℝ := fun n => (1/2 : ℝ)^n
  have hr : ∀ n, 0 < r n := fun n => pow_pos (by norm_num) n
  have hlim : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let χ : ℕ → R3 → ℝ := fun n => nativeTubeAxisCutoff (r n)
  have hχ (n : ℕ) : ContDiff ℝ ∞ (χ n) := nativeTubeAxisCutoff_contDiff (r n)
  have htd (i : ι) : Continuous (fun z => fderiv ℝ test z (v i)) :=
    (htest.continuous_fderiv (by simp)).clm_apply continuous_const
  have htestzero : ∀ z, z ∉ tsupport test → test z = 0 :=
    fun _ hz => image_eq_zero_of_notMem_tsupport hz
  have htdzero (i : ι) : ∀ z, z ∉ tsupport test → fderiv ℝ test z (v i) = 0 := by
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ hz]
    rfl
  have hIg : Integrable (fun z => g z * test z) :=
    nativeTubeLocalL2_testPairing_integrable U g hg (tsupport test) hsupp hsub
      test htest.continuous.continuousOn htestzero
  have hIf (i : ι) : Integrable (fun z => f i z * fderiv ℝ test z (v i)) :=
    nativeTubeLocalL2_testPairing_integrable U (f i) (hf i) (tsupport test) hsupp hsub
      (fun z => fderiv ℝ test z (v i)) (htd i).continuousOn (htdzero i)
  have hIb (n : ℕ) (i : ι) :
      Integrable (fun z => f i z * fderiv ℝ (χ n) z (v i) * test z) := by
    have hd : Continuous (fun z => fderiv ℝ (χ n) z (v i) * test z) :=
      (((hχ n).continuous_fderiv (by simp)).clm_apply continuous_const).mul htest.continuous
    have hi := nativeTubeLocalL2_testPairing_integrable U (f i) (hf i)
      (tsupport test) hsupp hsub (fun z => fderiv ℝ (χ n) z (v i) * test z)
      hd.continuousOn (fun z hz => by rw [htestzero z hz, mul_zero])
    simpa only [mul_assoc] using hi
  have hIm (n : ℕ) (i : ι) :
      Integrable (fun z => χ n z * f i z * fderiv ℝ test z (v i)) := by
    have hd : Continuous (fun z => χ n z * fderiv ℝ test z (v i)) :=
      (hχ n).continuous.mul (htd i)
    have hi := nativeTubeLocalL2_testPairing_integrable U (f i) (hf i)
      (tsupport test) hsupp hsub (fun z => χ n z * fderiv ℝ test z (v i))
      hd.continuousOn (fun z hz => by rw [htdzero i z hz, mul_zero])
    apply hi.congr
    exact Eventually.of_forall (fun z => by ring)
  have hidentity (n : ℕ) :
      (∑ i, (-(∫ z, f i z * fderiv ℝ (χ n) z (v i) * test z) -
        (∫ z, χ n z * f i z * fderiv ℝ test z (v i)))) =
      ∫ z, χ n z * g z * test z := by
    have htχ : ContDiff ℝ ∞ (fun z => χ n z * test z) := (hχ n).mul htest
    have hsχ : HasCompactSupport (fun z => χ n z * test z) := hsupp.mul_left
    have hsupport : tsupport (fun z => χ n z * test z) ⊆
        U ∩ {z | tubeBaseNormalCoordinates z ≠ 0} :=
      subset_inter (tsupport_mul_subset_right.trans hsub)
        (nativeTubeAxisCutoff_test_support (r n) (hr n) test)
    have hprod (z : R3) (i : ι) : fderiv ℝ (fun y => χ n y * test y) z (v i) =
        fderiv ℝ (χ n) z (v i) * test z + χ n z * fderiv ℝ test z (v i) := by
      rw [fderiv_fun_mul ((hχ n).differentiable (by simp) z)
        (htest.differentiable (by simp) z)]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    have hint (i : ι) : (∫ z, f i z * fderiv ℝ (fun y => χ n y * test y) z (v i)) =
        (∫ z, f i z * fderiv ℝ (χ n) z (v i) * test z) +
          (∫ z, χ n z * f i z * fderiv ℝ test z (v i)) := by
      rw [← integral_add (hIb n i) (hIm n i)]
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => by
        dsimp only
        rw [hprod z i]
        ring)
    calc
      _ = ∑ i, -(∫ z, f i z * fderiv ℝ (fun y => χ n y * test y) z (v i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hint i]
        ring
      _ = ∫ z, g z * (χ n z * test z) := hweak _ htχ hsχ hsupport
      _ = _ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun z => by ring)
  have hright : Tendsto (fun n => ∫ z, χ n z * g z * test z) atTop
      (𝓝 (∫ z, g z * test z)) := by
    simpa only [χ, mul_assoc] using
      nativeTubeAxisCutoff_integral_tendsto (fun z => g z * test z) hIg r hr hlim
  have hmain (i : ι) : Tendsto (fun n => ∫ z, χ n z * f i z * fderiv ℝ test z (v i)) atTop
      (𝓝 (∫ z, f i z * fderiv ℝ test z (v i))) := by
    simpa only [χ, mul_assoc] using nativeTubeAxisCutoff_integral_tendsto
      (fun z => f i z * fderiv ℝ test z (v i)) (hIf i) r hr hlim
  have hboundary (i : ι) : Tendsto (fun n =>
      ∫ z, f i z * fderiv ℝ (χ n) z (v i) * test z) atTop (𝓝 0) :=
    nativeTubeAxisCutoff_compact_test_boundary_tendsto_zero test htest.continuous hsupp
      (v i) (f i) (hf i _ hsupp hsub) r hr hlim
  have hleft : Tendsto (fun n => ∑ i,
      (-(∫ z, f i z * fderiv ℝ (χ n) z (v i) * test z) -
        (∫ z, χ n z * f i z * fderiv ℝ test z (v i)))) atTop
      (𝓝 (∑ i, -(∫ z, f i z * fderiv ℝ test z (v i)))) := by
    apply tendsto_finsetSum
    intro i hi
    simpa only [neg_zero, zero_sub] using (hboundary i).neg.sub (hmain i)
  exact tendsto_nhds_unique (hleft.congr' (Eventually.of_forall hidentity)) hright

end KnotHolonomy.ContractRevision20261020.NativeFredholm
