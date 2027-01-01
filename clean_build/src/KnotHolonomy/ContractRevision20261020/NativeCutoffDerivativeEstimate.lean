import KnotHolonomy.ContractRevision20261020.NativeCoordinateDerivativeBounds

/-! Uniform control of a genuine compact cutoff on the actual fixed chart.
The coefficient is multiplied BEFORE differentiation, and both resulting
terms are bounded on the original compact support. The constant depends on
the same cutoff, never on the tensor coefficient or its approximation index. -/
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal NNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {n : ℕ}

theorem nativeCutoff_partial_eLpNorm_restrict (f ψ : Model n → ℝ) (i : Fin n) :
    eLpNorm (fun z => fderiv ℝ (fun y => ψ y * f y) z
      (EuclideanSpace.basisFun (Fin n) ℝ i)) 2 volume =
    eLpNorm (fun z => fderiv ℝ (fun y => ψ y * f y) z
      (EuclideanSpace.basisFun (Fin n) ℝ i)) 2 (volume.restrict (tsupport ψ)) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict (isClosed_tsupport ψ).measurableSet]
  congr 1
  funext z
  by_cases hz : z ∈ tsupport ψ
  · rw [Set.indicator_of_mem hz]
  · rw [Set.indicator_of_notMem hz, nativeLocalCutoff_fderiv_zero f ψ z hz]
    rfl

/-- The two literal product-rule terms are controlled on the actual
compact support, including the differentiated cutoff term. -/
theorem nativeCutoff_partial_eLpNorm_le
    (U : Set (Model n)) (hU : IsOpen U) (f : Model n → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (ψ : Model n → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hsub : tsupport ψ ⊆ U)
    (B : ℝ) (hB : ∀ z ∈ tsupport ψ, ‖ψ z‖ ≤ B ∧ ‖fderiv ℝ ψ z‖ ≤ B)
    (i : Fin n) :
    eLpNorm (fun z => fderiv ℝ (fun y => ψ y * f y) z
      (EuclideanSpace.basisFun (Fin n) ℝ i)) 2 volume ≤
      ENNReal.ofReal B *
        (eLpNorm (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin n) ℝ i))
          2 (volume.restrict (tsupport ψ)) + eLpNorm f 2 (volume.restrict (tsupport ψ))) := by
  let e : Model n := EuclideanSpace.basisFun (Fin n) ℝ i
  have hp := nativeLocalCutoff_contDiff U hU f hf ψ hψ hsub
  have hproduct : AEStronglyMeasurable
      (fun z => fderiv ℝ (fun y => ψ y * f y) z e)
      (volume.restrict (tsupport ψ)) :=
    ((hp.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have hfmeas : AEStronglyMeasurable f (volume.restrict (tsupport ψ)) :=
    (hf.continuousOn.mono hsub).aestronglyMeasurable (isClosed_tsupport ψ).measurableSet
  have hdmeas : AEStronglyMeasurable (fun z => fderiv ℝ f z e)
      (volume.restrict (tsupport ψ)) :=
    (((hf.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const).mono hsub).aestronglyMeasurable
      (isClosed_tsupport ψ).measurableSet
  have hpoint (z : Model n) (hz : z ∈ tsupport ψ) :
      ‖fderiv ℝ (fun y => ψ y * f y) z e‖ ≤ B * (‖fderiv ℝ f z e‖ + ‖f z‖) := by
    have hDψ : ‖fderiv ℝ ψ z e‖ ≤ B := by
      calc
        _ ≤ ‖fderiv ℝ ψ z‖ * ‖e‖ := (fderiv ℝ ψ z).le_opNorm e
        _ = ‖fderiv ℝ ψ z‖ := by
          rw [show ‖e‖ = 1 from (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i, mul_one]
        _ ≤ B := (hB z hz).2
    rw [nativeLocalCutoff_fderiv U hU f hf ψ hψ z (hsub hz)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    calc
      _ ≤ ‖ψ z * fderiv ℝ f z e‖ + ‖f z * fderiv ℝ ψ z e‖ := norm_add_le _ _
      _ = ‖ψ z‖ * ‖fderiv ℝ f z e‖ + ‖f z‖ * ‖fderiv ℝ ψ z e‖ := by
        simp only [norm_mul]
      _ ≤ B * ‖fderiv ℝ f z e‖ + ‖f z‖ * B :=
        add_le_add (mul_le_mul_of_nonneg_right (hB z hz).1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hDψ (norm_nonneg _))
      _ = B * (‖fderiv ℝ f z e‖ + ‖f z‖) := by ring
  rw [nativeCutoff_partial_eLpNorm_restrict]
  calc
    _ ≤ ENNReal.ofReal B * eLpNorm (fun z => ‖fderiv ℝ f z e‖ + ‖f z‖)
        2 (volume.restrict (tsupport ψ)) := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hproduct
      filter_upwards [ae_restrict_mem (isClosed_tsupport ψ).measurableSet] with z hz
      rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg (fderiv ℝ f z e)) (norm_nonneg (f z)))]
      exact hpoint z hz
    _ ≤ _ := by
      apply mul_le_mul_right
      calc
        _ ≤ eLpNorm (fun z => ‖fderiv ℝ f z e‖) 2 (volume.restrict (tsupport ψ)) +
          eLpNorm (fun z => ‖f z‖) 2 (volume.restrict (tsupport ψ)) :=
            eLpNorm_add_le (by norm_num)
        _ = _ := by rw [eLpNorm_norm _ hdmeas, eLpNorm_norm _ hfmeas]

/-- One finite cutoff constant controls every ORIGINAL locally smooth
coefficient's localized L4 norm by its original local L2 data and partials. -/
theorem nativeCutoff_uniform_L4_bound
    (U : Set (Model 4)) (hU : IsOpen U) (ψ : Model 4 → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : Model 4 → ℝ), ContDiffOn ℝ ∞ f U →
      eLpNorm (fun z => ψ z * f z) 4 volume ≤
        nativeFourSobolevConstant * (∑ i : Fin 4,
          ENNReal.ofReal B *
            (eLpNorm (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i))
              2 (volume.restrict (tsupport ψ)) + eLpNorm f 2 (volume.restrict (tsupport ψ)))) := by
  obtain ⟨B0, hB0⟩ := hsupp.exists_bound_of_continuousOn hψ.continuous.continuousOn
  obtain ⟨B1, hB1⟩ := hsupp.exists_bound_of_continuousOn
    (hψ.continuous_fderiv (by simp)).continuousOn
  let B := max 0 (max B0 B1)
  have hB : ∀ z ∈ tsupport ψ, ‖ψ z‖ ≤ B ∧ ‖fderiv ℝ ψ z‖ ≤ B := by
    intro z hz
    exact ⟨(hB0 z hz).trans ((le_max_left B0 B1).trans (le_max_right 0 _)),
      (hB1 z hz).trans ((le_max_right B0 B1).trans (le_max_right 0 _))⟩
  refine ⟨B, le_max_left _ _, ?_⟩
  intro f hf
  apply (nativeLocalCutoff_L4_le_coordinate_derivatives U hU f hf ψ hψ hsupp hsub).trans
  apply mul_le_mul_right
  apply Finset.sum_le_sum
  intro i hi
  exact nativeCutoff_partial_eLpNorm_le U hU f hf ψ hψ hsub B hB i

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
