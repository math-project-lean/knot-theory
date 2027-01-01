import KnotHolonomy.ContractRevision20261020.NativeNormalAxisBoundary
import KnotHolonomy.ContractRevision20261020.NativeSmoothWeakTests
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Removal of the original codimension-two normal axis for the SAME scalar
weak derivative. The scalar is smooth only off that axis. Its actual
classical partial and value are locally L2. The proof uses actual compact
tests cut off away from the axis, then the verified vanishing boundary
term. No smooth extension or weak derivative across the axis is assumed.
-/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeNormalAxisWeakExtension
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open NativeNormalAxisCutoff NativeNormalAxisBoundary NativeNormalCoverAlmostEverywhere
open NativeCovariantCalculus

/-- Multiplying a compact smooth test by the actual tube cutoff leaves
its topological support a positive distance from the original axis. -/
theorem nativeNormalAxisCutoff_test_support
    (r : ℝ) (hr : 0 < r) (test : Model 4 → ℝ) :
    tsupport (fun z => nativeNormalAxisCutoff r z * test z) ⊆
      {z | ASDGeometry.normalProjection z ≠ 0} := by
  have hsub : tsupport (fun z => nativeNormalAxisCutoff r z * test z) ⊆
      {z | r ≤ ‖ASDGeometry.normalProjection z‖} := by
    change closure (support (fun z => nativeNormalAxisCutoff r z * test z)) ⊆ _
    apply closure_minimal _ (isClosed_le continuous_const
      ASDGeometry.normalProjection.continuous.norm)
    intro z hz
    by_contra hn
    have hc := nativeNormalAxisCutoff_zero r hr z (le_of_lt (lt_of_not_ge hn))
    exact hz (by simp only [hc,zero_mul])
  intro z hz hn
  have h := hsub hz
  change r ≤ ‖ASDGeometry.normalProjection z‖ at h
  rw [hn,norm_zero] at h
  exact hr.not_ge h

/-- The same integrable scalar is recovered by the actual bounded
cutoffs. Pointwise eventual equality holds almost everywhere because
the literal original normal axis has zero Lebesgue measure. -/
theorem nativeNormalAxisCutoff_integral_tendsto
    (h : Model 4 → ℝ) (hh : Integrable h)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, nativeNormalAxisCutoff (r n) z * h z)
      atTop (𝓝 (∫ z, h z)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => ‖h z‖)
  · intro n
    exact (nativeNormalAxisCutoff_contDiff (r n)).continuous.aestronglyMeasurable.mul
      hh.aestronglyMeasurable
  · exact hh.norm
  · intro n
    exact Eventually.of_forall (fun z => by
      obtain ⟨hc0,hc1⟩ := nativeNormalAxisCutoff_bounds (r n) z
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hc0]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 (norm_nonneg (h z)))
  · filter_upwards [actualNormalProjection_ne_zero_ae] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [nativeNormalAxisCutoff_eventually_one r hr hlim z hz] with n hn
    simp only [hn,one_mul]

/-- The actual classical derivative off the original normal axis is
the full weak derivative of the SAME scalar. The equation is tested
against every genuine compact smooth test in the original Model 4.
Values on the null axis remain the original values. -/
theorem nativeNormalAxis_offAxis_partial_test_identity
    (f g : Model 4 → ℝ) (v : Model 4)
    (hf : LocallyL2 (Set.univ : Set (Model 4)) f)
    (hg : LocallyL2 (Set.univ : Set (Model 4)) g)
    (hsmooth : ∀ z, ASDGeometry.normalProjection z ≠ 0 → ContDiffAt ℝ ∞ f z)
    (hder : ∀ z, ASDGeometry.normalProjection z ≠ 0 → g z = fderiv ℝ f z v)
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupp : HasCompactSupport test) :
    (∫ z, g z * test z) = -(∫ z, f z * fderiv ℝ test z v) := by
  let r : ℕ → ℝ := fun n => (1/2 : ℝ)^n
  have hr : ∀ n, 0 < r n := fun n => pow_pos (by norm_num) n
  have hlim : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let χ : ℕ → Model 4 → ℝ := fun n => nativeNormalAxisCutoff (r n)
  have hχ (n : ℕ) : ContDiff ℝ ∞ (χ n) := nativeNormalAxisCutoff_contDiff (r n)
  have htd : Continuous (fun z => fderiv ℝ test z v) :=
    (htest.continuous_fderiv (by simp)).clm_apply continuous_const
  have htestzero : ∀ z, z ∉ tsupport test → test z = 0 :=
    fun _ hz => image_eq_zero_of_notMem_tsupport hz
  have htdzero : ∀ z, z ∉ tsupport test → fderiv ℝ test z v = 0 := by
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ hz]
    rfl
  have hIg : Integrable (fun z => g z * test z) :=
    nativeLocalL2_testPairing_integrable Set.univ g hg (tsupport test) hsupp
      (Set.subset_univ _) test htest.continuous.continuousOn htestzero
  have hIf : Integrable (fun z => f z * fderiv ℝ test z v) :=
    nativeLocalL2_testPairing_integrable Set.univ f hf (tsupport test) hsupp
      (Set.subset_univ _) (fun z => fderiv ℝ test z v) htd.continuousOn htdzero
  have hIb (n : ℕ) : Integrable (fun z => f z * fderiv ℝ (χ n) z v * test z) := by
    have hd : Continuous (fun z => fderiv ℝ (χ n) z v * test z) :=
      (((hχ n).continuous_fderiv (by simp)).clm_apply continuous_const).mul htest.continuous
    have hi := nativeLocalL2_testPairing_integrable Set.univ f hf (tsupport test) hsupp
      (Set.subset_univ _) (fun z => fderiv ℝ (χ n) z v * test z) hd.continuousOn
      (fun z hz => by rw [htestzero z hz,mul_zero])
    simpa only [mul_assoc] using hi
  have hIm (n : ℕ) : Integrable (fun z => χ n z * f z * fderiv ℝ test z v) := by
    have hd : Continuous (fun z => χ n z * fderiv ℝ test z v) := (hχ n).continuous.mul htd
    have hi := nativeLocalL2_testPairing_integrable Set.univ f hf (tsupport test) hsupp
      (Set.subset_univ _) (fun z => χ n z * fderiv ℝ test z v) hd.continuousOn
      (fun z hz => by rw [htdzero z hz,mul_zero])
    apply hi.congr
    exact Eventually.of_forall (fun z => by ring)
  have hidentity (n : ℕ) :
      (∫ z, χ n z * g z * test z) =
        -(∫ z, f z * fderiv ℝ (χ n) z v * test z) -
          (∫ z, χ n z * f z * fderiv ℝ test z v) := by
    have htχ : ContDiff ℝ ∞ (fun z => χ n z * test z) := (hχ n).mul htest
    have hsχ : HasCompactSupport (fun z => χ n z * test z) := hsupp.mul_left
    have hU : IsOpen {z : Model 4 | ASDGeometry.normalProjection z ≠ 0} :=
      (isOpen_ne (x := (0 : Model 2))).preimage ASDGeometry.normalProjection.continuous
    have hfU : ContDiffOn ℝ ∞ f {z : Model 4 | ASDGeometry.normalProjection z ≠ 0} :=
      fun z hz => (hsmooth z hz).contDiffWithinAt
    have hIBP := nativeLocalSmooth_partial_test_identity _ hU f hfU v
      (fun z => χ n z * test z) htχ hsχ (nativeNormalAxisCutoff_test_support (r n) (hr n) test)
    have hprod (z : Model 4) : fderiv ℝ (fun y => χ n y * test y) z v =
        fderiv ℝ (χ n) z v * test z + χ n z * fderiv ℝ test z v := by
      rw [fderiv_fun_mul ((hχ n).differentiable (by simp) z)
        (htest.differentiable (by simp) z)]
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    calc
      _ = ∫ z, fderiv ℝ f z v * (χ n z * test z) := by
        apply integral_congr_ae
        filter_upwards [actualNormalProjection_ne_zero_ae] with z hz
        rw [hder z hz]
        ring
      _ = -(∫ z, f z * fderiv ℝ (fun y => χ n y * test y) z v) := hIBP
      _ = -((∫ z, f z * fderiv ℝ (χ n) z v * test z) +
          (∫ z, χ n z * f z * fderiv ℝ test z v)) := by
        congr 1
        rw [← integral_add (hIb n) (hIm n)]
        apply integral_congr_ae
        exact Eventually.of_forall (fun z => by
          dsimp only
          rw [hprod z]
          ring)
      _ = _ := by ring
  have hleft : Tendsto (fun n => ∫ z, χ n z * g z * test z) atTop
      (𝓝 (∫ z, g z * test z)) := by
    simpa only [χ,mul_assoc] using
      nativeNormalAxisCutoff_integral_tendsto (fun z => g z * test z) hIg r hr hlim
  have hmain : Tendsto (fun n => ∫ z, χ n z * f z * fderiv ℝ test z v) atTop
      (𝓝 (∫ z, f z * fderiv ℝ test z v)) := by
    simpa only [χ,mul_assoc] using nativeNormalAxisCutoff_integral_tendsto
      (fun z => f z * fderiv ℝ test z v) hIf r hr hlim
  have hboundary : Tendsto (fun n => ∫ z, f z * fderiv ℝ (χ n) z v * test z)
      atTop (𝓝 0) := nativeNormalAxisCutoff_compact_test_boundary_tendsto_zero
        test htest.continuous hsupp v f (hf _ hsupp (Set.subset_univ _)) r hr hlim
  have hright : Tendsto (fun n => ∫ z, χ n z * g z * test z) atTop
      (𝓝 (-(∫ z, f z * fderiv ℝ test z v))) := by
    have h := hboundary.neg.sub hmain
    simp only [neg_zero,zero_sub] at h
    exact h.congr' (Eventually.of_forall (fun n => (hidentity n).symm))
  exact tendsto_nhds_unique hleft hright

/-- Whole-space L2 wrapper for the SAME scalar and every original
Euclidean partial. This is the concrete input to the weak H1 graph. -/
theorem nativeNormalAxis_full_weak_partials
    (f : Model 4 → ℝ) (g : Fin 4 → Model 4 → ℝ)
    (hf : MemLp f 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hsmooth : ∀ z, ASDGeometry.normalProjection z ≠ 0 → ContDiffAt ℝ ∞ f z)
    (hder : ∀ i z, ASDGeometry.normalProjection z ≠ 0 →
      g i z = fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) :
    ∀ (i : Fin 4) (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      (∫ z, f z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
        -(∫ z, g i z * test z) := by
  intro i test htest hsupp
  have h := nativeNormalAxis_offAxis_partial_test_identity f (g i)
    (EuclideanSpace.basisFun (Fin 4) ℝ i)
    (fun C _ _ => hf.restrict C) (fun C _ _ => (hg i).restrict C)
    hsmooth (hder i) test htest hsupp
  linarith

end KnotHolonomy.ContractRevision20261020.NativeNormalAxisWeakExtension
