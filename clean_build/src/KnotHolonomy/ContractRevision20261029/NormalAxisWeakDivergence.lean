import KnotHolonomy.ContractRevision20261020.NativeNormalAxisWeakExtension
import KnotHolonomy.ContractRevision20261029.NativeLocalL1Tests

/-! Removal of the ORIGINAL codimension-two axis for a finite weak
first-order system in the original four-dimensional normal coordinates.
Only local L2 of its actual coefficients and local L1 of the whole source
are needed. No individual derivatives or smooth extension are assumed.
The proof reuses the original verified normal cutoffs and shrinking-tube
L2 boundary estimate. Its direct application is the actual physical
three-form's weak exterior derivative across the original surface axis.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261029.NormalAxisWeakDivergence
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeNormalAxisCutoff
open KnotHolonomy.ContractRevision20261020.NativeNormalAxisBoundary
open KnotHolonomy.ContractRevision20261020.NativeNormalAxisWeakExtension
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029.NativeLocalL1Tests

theorem normalAxis_weakSystem_extension
    {ι : Type*} [Fintype ι]
    (U : Set (Model 4)) (f : ι → Model 4 → ℝ) (v : ι → Model 4) (g : Model 4 → ℝ)
    (hf : ∀ i, LocallyL2 U (f i))
    (hg : ∀ C : Set (Model 4), IsCompact C → C ⊆ U → MemLp g 1 (volume.restrict C))
    (hweak : ∀ (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U ∩ {z | ASDGeometry.normalProjection z ≠ 0} →
      (∑ i, -(∫ z, f i z * fderiv ℝ test z (v i))) = ∫ z, g z * test z)
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupp : HasCompactSupport test) (hsub : tsupport test ⊆ U) :
    (∑ i, -(∫ z, f i z * fderiv ℝ test z (v i))) = ∫ z, g z * test z := by
  classical
  let r : ℕ → ℝ := fun n => (1/2 : ℝ)^n
  have hr : ∀ n, 0 < r n := fun n => pow_pos (by norm_num) n
  have hlim : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let χ : ℕ → Model 4 → ℝ := fun n => nativeNormalAxisCutoff (r n)
  have hχ (n : ℕ) : ContDiff ℝ ∞ (χ n) := nativeNormalAxisCutoff_contDiff (r n)
  have htd (i : ι) : Continuous (fun z => fderiv ℝ test z (v i)) :=
    (htest.continuous_fderiv (by simp)).clm_apply continuous_const
  have htestzero : ∀ z, z ∉ tsupport test → test z = 0 :=
    fun _ hz => image_eq_zero_of_notMem_tsupport hz
  have htdzero (i : ι) : ∀ z, z ∉ tsupport test → fderiv ℝ test z (v i) = 0 := by
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ hz]
    rfl
  have hIg : Integrable (fun z => g z * test z) :=
    local_L1_testPairing_integrable (tsupport test) hsupp g test (hg _ hsupp hsub)
      htest.continuous.continuousOn htestzero
  have hIf (i : ι) : Integrable (fun z => f i z * fderiv ℝ test z (v i)) :=
    nativeLocalL2_testPairing_integrable U (f i) (hf i) (tsupport test) hsupp hsub
      (fun z => fderiv ℝ test z (v i)) (htd i).continuousOn (htdzero i)
  have hIb (n : ℕ) (i : ι) :
      Integrable (fun z => f i z * fderiv ℝ (χ n) z (v i) * test z) := by
    have hd : Continuous (fun z => fderiv ℝ (χ n) z (v i) * test z) :=
      (((hχ n).continuous_fderiv (by simp)).clm_apply continuous_const).mul htest.continuous
    have hi := nativeLocalL2_testPairing_integrable U (f i) (hf i)
      (tsupport test) hsupp hsub (fun z => fderiv ℝ (χ n) z (v i) * test z)
      hd.continuousOn (fun z hz => by rw [htestzero z hz, mul_zero])
    simpa only [mul_assoc] using hi
  have hIm (n : ℕ) (i : ι) :
      Integrable (fun z => χ n z * f i z * fderiv ℝ test z (v i)) := by
    have hd : Continuous (fun z => χ n z * fderiv ℝ test z (v i)) :=
      (hχ n).continuous.mul (htd i)
    have hi := nativeLocalL2_testPairing_integrable U (f i) (hf i)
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
        U ∩ {z | ASDGeometry.normalProjection z ≠ 0} :=
      subset_inter (tsupport_mul_subset_right.trans hsub)
        (nativeNormalAxisCutoff_test_support (r n) (hr n) test)
    have hprod (z : Model 4) (i : ι) : fderiv ℝ (fun y => χ n y * test y) z (v i) =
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
      nativeNormalAxisCutoff_integral_tendsto (fun z => g z * test z) hIg r hr hlim
  have hmain (i : ι) : Tendsto (fun n => ∫ z, χ n z * f i z * fderiv ℝ test z (v i)) atTop
      (𝓝 (∫ z, f i z * fderiv ℝ test z (v i))) := by
    simpa only [χ, mul_assoc] using nativeNormalAxisCutoff_integral_tendsto
      (fun z => f i z * fderiv ℝ test z (v i)) (hIf i) r hr hlim
  have hboundary (i : ι) : Tendsto (fun n =>
      ∫ z, f i z * fderiv ℝ (χ n) z (v i) * test z) atTop (𝓝 0) :=
    nativeNormalAxisCutoff_compact_test_boundary_tendsto_zero test htest.continuous hsupp
      (v i) (f i) (hf i _ hsupp hsub) r hr hlim
  have hleft : Tendsto (fun n => ∑ i,
      (-(∫ z, f i z * fderiv ℝ (χ n) z (v i) * test z) -
        (∫ z, χ n z * f i z * fderiv ℝ test z (v i)))) atTop
      (𝓝 (∑ i, -(∫ z, f i z * fderiv ℝ test z (v i)))) := by
    apply tendsto_finsetSum
    intro i hi
    simpa only [neg_zero, zero_sub] using (hboundary i).neg.sub (hmain i)
  exact tendsto_nhds_unique (hleft.congr' (Eventually.of_forall hidentity)) hright


#print axioms normalAxis_weakSystem_extension
end KnotHolonomy.ContractRevision20261029.NormalAxisWeakDivergence
end
