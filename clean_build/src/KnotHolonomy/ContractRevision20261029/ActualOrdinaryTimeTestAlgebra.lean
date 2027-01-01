import KnotHolonomy.ContractRevision20261029.ActualOrdinaryTimeDual
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryWeakMetricGreen
import KnotHolonomy.ContractRevision20261029.ActualParallelTimeTestAlgebra

/-! Ordered-slot algebra for the original ordinary metric-dual time test.
Its covector parallel equation cancels exactly the first LC slot; raising
with the SAME inverse metric recovers the actual variable time vector. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryTimeTestAlgebra
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
open ActualOrdinaryRankTwoGreen ActualOrdinaryGreenLowerCoefficients ActualOrdinaryWeakMetricGreen

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem ordinaryWeakTwoDerivative_parallel_smul
    (g : SmoothMetric (n := n) M) (q : M) (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (tau : Fin n → Model n → ℝ) (dtau : Fin n → Fin n → Model n → ℝ)
    (v : Fin n → Model n → W) (dv : Fin n → Fin n → Model n → W)
    (z : Model n) (a c d : Fin n)
    (htau : dtau a c z = ∑ e : Fin n, christoffel g q z e a c * tau e z) :
    ordinaryWeakTwoDerivative g q B (fun c d y => tau c y • v d y)
      (fun a c d y => dtau a c y • v d y + tau c y • dv a d y) a c d z =
      tau c z • ordinaryWeakOneDerivative g q B v dv a d z := by
  simp only [ordinaryWeakTwoDerivative,ordinaryWeakOneDerivative,ordinaryTwoLower,ordinaryOneLower,
    htau,map_smul,smul_add,smul_sub,Finset.smul_sum,Finset.sum_smul,mul_smul]
  have hswap : (∑ e : Fin n, christoffel g q z e a d • tau c z • v e z) =
      ∑ e : Fin n, tau c z • christoffel g q z e a d • v e z := by
    apply Finset.sum_congr rfl
    intro e _
    exact smul_comm _ _ _
  rw [hswap]
  abel

theorem ordinaryTwoDerivative_parallel_smul
    (g : SmoothMetric (n := n) M) (q : M) (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (tau : Fin n → Model n → ℝ) (v : Fin n → Model n → W) (z : Model n)
    (htau : ∀ c, DifferentiableAt ℝ (tau c) z) (hv : ∀ d, DifferentiableAt ℝ (v d) z)
    (hparallel : ∀ a c : Fin n,
      fderiv ℝ (tau c) z (EuclideanSpace.basisFun (Fin n) ℝ a) =
        ∑ e : Fin n, christoffel g q z e a c*tau e z) (a c d : Fin n) :
    ordinaryTwoDerivative g q B (fun c d y => tau c y • v d y) a c d z =
      tau c z • ordinaryOneDerivative g q B v a d z := by
  unfold ordinaryTwoDerivative
  rw [fderiv_fun_smul (htau c) (hv d)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply]
  have h := ordinaryWeakTwoDerivative_parallel_smul g q B tau
    (fun a c y => fderiv ℝ (tau c) y (EuclideanSpace.basisFun (Fin n) ℝ a))
    v (fun a d y => fderiv ℝ (v d) y (EuclideanSpace.basisFun (Fin n) ℝ a)) z a c d
    (hparallel a c)
  simpa only [ordinaryWeakTwoDerivative,ordinaryWeakOneDerivative,ordinaryTwoLower,ordinaryOneLower,
    ordinaryOneDerivative,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using h

theorem ordinaryRankTwo_parallelDual_contraction
    (g : SmoothMetric (n := n) M) (q : M) (tau : Fin n → Model n → ℝ)
    (X z : Model n)
    (hraise : ∀ a : Fin n, (∑ c : Fin n, ordinaryInverseMetric g q z a c*tau c z)=X a)
    (u v : Fin n → W) (D Q : Fin n → Fin n → W) :
    (∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
      ordinaryRankTwoGreenWeight g q a c b d z *
        (inner ℝ (D a b) (tau c z • v d)+
          inner ℝ (u b) (tau c z • Q a d))) =
      ∑ b : Fin n, ∑ d : Fin n, ordinaryScalarGreenWeight g q b d z *
        (inner ℝ (∑ a : Fin n, X a • D a b) (v d)+
          inner ℝ (u b) (∑ a : Fin n, X a • Q a d)) := by
  have he (a b d : Fin n) :
      (∑ c : Fin n, ordinaryRankTwoGreenWeight g q a c b d z *
        (inner ℝ (D a b) (tau c z • v d)+
          inner ℝ (u b) (tau c z • Q a d))) =
      ordinaryScalarGreenWeight g q b d z * X a *
        (inner ℝ (D a b) (v d)+inner ℝ (u b) (Q a d)) := by
    simp only [ordinaryRankTwoGreenWeight,ordinaryScalarGreenWeight,real_inner_smul_right]
    calc
      _ = (∑ c : Fin n, ordinaryInverseMetric g q z a c * tau c z) *
          (ordinaryVolumeDensity g q z * ordinaryInverseMetric g q z b d *
            (inner ℝ (D a b) (v d)+inner ℝ (u b) (Q a d))) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = _ := by rw [hraise]; ring
  calc
    _ = ∑ b : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ c : Fin n,
        ordinaryRankTwoGreenWeight g q a c b d z *
          (inner ℝ (D a b) (tau c z • v d)+
            inner ℝ (u b) (tau c z • Q a d)) := by
      rw [nativeSum_four_reorder]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_comm
    _ = _ := by
      simp_rw [he]
      simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
        Finset.sum_add_distrib,Finset.mul_sum,mul_add,mul_assoc]

#print axioms ordinaryWeakTwoDerivative_parallel_smul
#print axioms ordinaryTwoDerivative_parallel_smul
#print axioms ordinaryRankTwo_parallelDual_contraction
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryTimeTestAlgebra
end
