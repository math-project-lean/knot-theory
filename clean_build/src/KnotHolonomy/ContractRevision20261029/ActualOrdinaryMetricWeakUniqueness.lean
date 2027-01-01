import KnotHolonomy.ContractRevision20261029.ActualOrdinaryTimeGreen

set_option synthInstance.maxHeartbeats 1000000

/-! Distributional uniqueness for the original ordinary metric-density
pairing. Compact smooth tests separate SAME locally L2 coefficients on
the actual chart; no continuation of the metric beyond that chart is used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryMetricWeakUniqueness
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates NativeModelTensorCoefficients
open ActualOrdinaryRankTwoGreen ActualOrdinaryGreenLowerCoefficients

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Model 4) N] [IsManifold (𝓡 4) ∞ N]

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem ordinaryMetricWeightedRows_injective
    (g : SmoothMetric (n := 4) N) (q : N) (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) q).target) (x : Fin 4 → ℝ)
    (hx : ∀ j, (∑ i : Fin 4, ordinaryScalarGreenWeight g q i j z*x i)=0) :
    ∀ i, x i=0 := by
  have hdet := actualChartMetric_det_pos g q z hz
  have hrho : ordinaryVolumeDensity g q z ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  have hrow (j) : (∑ i : Fin 4, ordinaryInverseMetric g q z i j*x i)=0 := by
    have h := hx j
    simp only [ordinaryScalarGreenWeight,mul_assoc,← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left hrho
  have hHG : ordinaryInverseMetric g q z * chartMetric g q z=1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet.ne')
  intro b
  calc
    x b = ∑ i : Fin 4, (ordinaryInverseMetric g q z * chartMetric g q z) i b*x i := by
      rw [hHG]
      simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    _ = ∑ j : Fin 4, chartMetric g q z j b*
        (∑ i : Fin 4, ordinaryInverseMetric g q z i j*x i) := by
      simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by simp only [hrow,mul_zero,Finset.sum_const_zero]

/-- The full metric density, inverse Gram and arbitrary original finite
fiber basis are retained. No orthonormality premise on coefficientBasis
is needed for separating the actual normal vector coefficients. -/
theorem actualOrdinaryMetric_weak_zero
    (g : SmoothMetric (n := 4) N) (q : N) (U : Set (Model 4)) (hU : IsOpen U)
    (hUQ : U ⊆ (extChartAt (𝓡 4) q).target)
    (M : Fin 4 → Model 4 → AdjointModel)
    (hM : ∀ i P, IsCompact P → P ⊆ U → MemLp (M i) 2 (volume.restrict P))
    (hweak : ∀ T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel,
      ContDiff ℝ ∞ T → HasCompactSupport T → tsupport T ⊆ U →
        (∫ z, ∑ i : Fin 4, ∑ j : Fin 4, ordinaryScalarGreenWeight g q i j z *
          inner ℝ (M i z) (T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j))) = 0) :
    ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ U → ∀ i, M i z = 0 := by
  let f := fun (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) (z : Model 4) =>
    ∑ i : Fin 4, ordinaryScalarGreenWeight g q i j z * inner ℝ (M i z) (ASDDomains.coefficientBasis out)
  have hflocal (j out) : LocallyL2 U (f j out) := by
    have hMi (i) : LocallyL2 U (fun z => inner ℝ (M i z) (ASDDomains.coefficientBasis out)) := by
      intro P hP hPU
      have hh := (innerSL ℝ (ASDDomains.coefficientBasis out)).comp_memLp' (hM i P hP hPU)
      change MemLp (fun z => inner ℝ (ASDDomains.coefficientBasis out) (M i z)) 2
        (volume.restrict P) at hh
      simpa only [real_inner_comm] using hh
    intro P hP hPU
    apply memLp_finsetSum
    intro i _
    simpa only [mul_comm] using nativeLocallyL2_mul_continuousOn U _
      (ordinaryScalarGreenWeight g q i j) (hMi i)
      ((ordinaryScalarGreenWeight_contDiffOn g q i j).mono hUQ).continuousOn P hP hPU
  have hz (j out) : ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ U → f j out z=0 := by
    apply nativeLocallyL2_ae_zero_of_test_identity U hU _ (hflocal j out)
    intro psi hp hc hs
    let e : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel :=
      actualModelTensorFromCoefficients (fun index : Fin 1 → Fin 4 =>
        if index 0=j then ASDDomains.coefficientBasis out else 0)
    let T := fun z => psi z • e
    have hT : ContDiff ℝ ∞ T := hp.smul_const e
    have hTc : HasCompactSupport T := hc.smul_right
    have hTs : tsupport T ⊆ U := (tsupport_smul_subset_left _ _).trans hs
    have he (d : Fin 4) : e (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ d) =
        if d=j then ASDDomains.coefficientBasis out else 0 :=
      actualModelTensorFromCoefficients_basis _ (fun _ => d)
    have hh := hweak T hT hTc hTs
    have heq (z) : (∑ i : Fin 4, ∑ d : Fin 4, ordinaryScalarGreenWeight g q i d z *
        inner ℝ (M i z) (T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ d))) = psi z*f j out z := by
      simp only [T,ContinuousMultilinearMap.smul_apply,he,
        real_inner_smul_right,apply_ite,inner_zero_right,mul_ite,mul_zero,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true,f,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simpa only [heq] using hh
  have hzall : ∀ᵐ z ∂(volume : Measure (Model 4)), ∀ j out, z ∈ U → f j out z=0 :=
    ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun out => hz j out))
  filter_upwards [hzall] with z hz
  intro hzU i
  have hi (out : Fin ASDDomains.coefficientDimension) :
      inner ℝ (M i z) (ASDDomains.coefficientBasis out)=0 :=
    ordinaryMetricWeightedRows_injective g q z (hUQ hzU)
      (fun k => inner ℝ (M k z) (ASDDomains.coefficientBasis out))
      (fun j => hz j out hzU) i
  have hself : inner ℝ (M i z) (M i z)=0 := by
    conv_lhs => rhs; rw [← ASDDomains.coefficientBasis.sum_repr (M i z)]
    simp only [inner_sum,real_inner_smul_right,hi,mul_zero,Finset.sum_const_zero]
  exact inner_self_eq_zero.mp hself

#print axioms ordinaryMetricWeightedRows_injective
#print axioms actualOrdinaryMetric_weak_zero
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryMetricWeakUniqueness
end
