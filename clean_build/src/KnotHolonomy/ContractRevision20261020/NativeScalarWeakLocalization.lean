import KnotHolonomy.ContractRevision20261020.NativeWeakPartialLocalL2
import KnotHolonomy.ContractRevision20261020.NativeLocalL2Limits

/-! A genuine local scalar weak derivative, localized by a smooth compact
cutoff inside its actual chart, becomes a GLOBAL L² weak derivative.
Both functions remain the explicit products of the SAME original scalar
coefficient and SAME original corrected partial. Every Bochner integral
is proved integrable before any sum is split. -/
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

variable {n : ℕ}

/-- The two exact localized scalar functions are globally L². -/
theorem nativeLocalWeakDirectional_cutoff_memLp
    (U : Set (Model n)) (f df : Model n → ℝ) (v : Model n)
    (hf : LocallyL2 U f) (hdf : LocallyL2 U df)
    (psi : Model n → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hcompact : HasCompactSupport psi) (hsub : tsupport psi ⊆ U) :
    MemLp (fun z => psi z * f z) 2 volume ∧
      MemLp (fun z => psi z * df z + fderiv ℝ psi z v * f z) 2 volume := by
  have hDpsi : Continuous (fun z => fderiv ℝ psi z v) :=
    (hpsi.continuous_fderiv (by simp)).clm_apply continuous_const
  have hzero (z : Model n) (hz : z ∉ tsupport psi) : psi z = 0 :=
    image_eq_zero_of_notMem_tsupport hz
  have hDzero (z : Model n) (hz : z ∉ tsupport psi) : fderiv ℝ psi z v = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ hz]
    rfl
  refine ⟨nativeLocallyL2_compact_mul_memLp U f psi hf (tsupport psi) hcompact hsub
    hpsi.continuous.continuousOn hzero, ?_⟩
  exact (nativeLocallyL2_compact_mul_memLp U df psi hdf (tsupport psi) hcompact hsub
    hpsi.continuous.continuousOn hzero).add
    (nativeLocallyL2_compact_mul_memLp U f (fun z => fderiv ℝ psi z v) hf
      (tsupport psi) hcompact hsub hDpsi.continuousOn hDzero)

/-- The product rule for the SAME actual weak scalar derivative, with a
compact cutoff. The conclusion permits every global compact smooth test. -/
theorem nativeLocalWeakDirectional_cutoff_test_identity
    (U : Set (Model n)) (f df : Model n → ℝ) (v : Model n)
    (hf : LocallyL2 U f) (hdf : LocallyL2 U df)
    (hweak : ∀ (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, df z * test z) = -(∫ z, f z * fderiv ℝ test z v))
    (psi : Model n → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hcompact : HasCompactSupport psi) (hsub : tsupport psi ⊆ U)
    (test : Model n → ℝ) (htest : ContDiff ℝ ∞ test) (htcompact : HasCompactSupport test) :
    (∫ z, (psi z * df z + fderiv ℝ psi z v * f z) * test z) =
      -(∫ z, (psi z * f z) * fderiv ℝ test z v) := by
  have hDpsi : Continuous (fun z => fderiv ℝ psi z v) :=
    (hpsi.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDtest : Continuous (fun z => fderiv ℝ test z v) :=
    (htest.continuous_fderiv (by simp)).clm_apply continuous_const
  have hI1 : Integrable (fun z => df z * (psi z * test z)) :=
    nativeLocalL2_testPairing_integrable U df hdf (tsupport psi) hcompact hsub
      (fun z => psi z * test z) (hpsi.continuous.mul htest.continuous).continuousOn
      (fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])
  have hI2 : Integrable (fun z => f z * (fderiv ℝ psi z v * test z)) :=
    nativeLocalL2_testPairing_integrable U f hf (tsupport psi) hcompact hsub
      (fun z => fderiv ℝ psi z v * test z) (hDpsi.mul htest.continuous).continuousOn
      (fun z hz => by rw [fderiv_of_notMem_tsupport ℝ hz]; simp only [zero_apply, zero_mul])
  have hI3 : Integrable (fun z => f z * (psi z * fderiv ℝ test z v)) :=
    nativeLocalL2_testPairing_integrable U f hf (tsupport psi) hcompact hsub
      (fun z => psi z * fderiv ℝ test z v) (hpsi.continuous.mul hDtest).continuousOn
      (fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])
  have hprod := hweak (psi * test) (hpsi.mul htest) hcompact.mul_right
    (tsupport_mul_subset_left.trans hsub)
  have hderivative : (fun z => f z * fderiv ℝ (psi * test) z v) =
      (fun z => f z * (psi z * fderiv ℝ test z v) +
        f z * (fderiv ℝ psi z v * test z)) := by
    funext z
    rw [fderiv_mul (hpsi.differentiable (by simp) z) (htest.differentiable (by simp) z)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Pi.add_apply]
    ring
  rw [hderivative, integral_add hI3 hI2] at hprod
  have hleft : (fun z => (psi z * df z + fderiv ℝ psi z v * f z) * test z) =
      (fun z => df z * (psi z * test z) + f z * (fderiv ℝ psi z v * test z)) := by
    funext z
    ring
  calc
    _ = (∫ z, df z * (psi z * test z)) +
        (∫ z, f z * (fderiv ℝ psi z v * test z)) := by
      rw [hleft, integral_add hI1 hI2]
    _ = -(∫ z, f z * (psi z * fderiv ℝ test z v)) := by
      change (∫ z, df z * (psi z * test z)) = _ at hprod
      linarith
    _ = _ := by
      apply congrArg Neg.neg
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => by ring)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
