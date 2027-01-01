import KnotHolonomy.ContractRevision20261029.ActualNormalTimeLiftGeometry
import KnotHolonomy.ContractRevision20261029.ActualMaximalNormalRoughGreen

/-! The metric dual of the SAME actual parallel time lift and its
rank-two test contraction. These are literal finite-coordinate identities
for the original metric, full connection and ordered covariant slots. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualParallelTimeTestAlgebra
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeModelCovariantTensor
open ActualNormalRankTwoGreen ActualNormalRankTwoIntegration ActualMetricGreenLowerCoefficients
open ActualWeakMetricGreen

variable {n : ℕ}

def modelMetricTimeDual (g : SmoothMetric (n := n) (Model n))
    (X : Model n → Model n) (c : Fin n) (z : Model n) : ℝ :=
  ∑ k : Fin n, chartMetric g (0 : Model n) z c k * X z k

private theorem model_domain (z : Model n) : z ∈ (extChartAt (𝓡 n) (0 : Model n)).target := by
  simp only [extChartAt_model_space_eq_id,PartialEquiv.refl_target,mem_univ]

theorem modelMetricTimeDual_contDiffAt
    (g : SmoothMetric (n := n) (Model n)) (X : Model n → Model n)
    (z : Model n) (hX : ContDiffAt ℝ ∞ X z) (c : Fin n) :
    ContDiffAt ℝ ∞ (modelMetricTimeDual g X c) z := by
  apply ContDiffAt.sum
  intro k _
  exact ((g.coefficients_smooth (0 : Model n) c k).contDiffAt
    ((isOpen_extChartAt_target (0 : Model n)).mem_nhds (model_domain z))).mul
      ((PiLp.proj 2 (fun _ : Fin n => ℝ) k : Model n →L[ℝ] ℝ).contDiff.contDiffAt.comp z hX)

theorem modelMetricTimeDual_raised
    (g : SmoothMetric (n := n) (Model n)) (X : Model n → Model n) (z : Model n) (a : Fin n) :
    (∑ c : Fin n, modelInverseMetric g z a c * modelMetricTimeDual g X c z) = X z a := by
  have hu : IsUnit (chartMetric g (0 : Model n) z).det :=
    isUnit_iff_ne_zero.mpr (actualChartMetric_det_pos g (0 : Model n) z (model_domain z)).ne'
  change ((chartMetric g (0 : Model n) z)⁻¹ *ᵥ
    ((chartMetric g (0 : Model n) z) *ᵥ (fun j => X z j))) a = X z a
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hu,Matrix.one_mulVec]

/-- Lowering the actual parallel vector preserves its parallel equation,
with the original Christoffel coefficients and no fixed-frame replacement. -/
theorem modelMetricTimeDual_parallel
    (g : SmoothMetric (n := n) (Model n)) (X : Model n → Model n)
    (z : Model n) (hX : ContDiffAt ℝ ∞ X z)
    (hparallel : ∀ a k : Fin n,
      fderiv ℝ (fun y => X y k) z (EuclideanSpace.basisFun (Fin n) ℝ a) =
        -(∑ e : Fin n, christoffel g (0 : Model n) z k a e * X z e)) (a c : Fin n) :
    fderiv ℝ (modelMetricTimeDual g X c) z (EuclideanSpace.basisFun (Fin n) ℝ a) =
      ∑ e : Fin n, christoffel g (0 : Model n) z e a c * modelMetricTimeDual g X e z := by
  have hG (k : Fin n) : DifferentiableAt ℝ (fun y => chartMetric g (0 : Model n) y c k) z :=
    ((g.coefficients_smooth (0 : Model n) c k).contDiffAt
      ((isOpen_extChartAt_target (0 : Model n)).mem_nhds (model_domain z))).differentiableAt (by simp)
  have hcomp (k : Fin n) : DifferentiableAt ℝ (fun y => X y k) z :=
    ((PiLp.proj 2 (fun _ : Fin n => ℝ) k : Model n →L[ℝ] ℝ).differentiableAt.comp z
      (hX.differentiableAt (by simp)))
  unfold modelMetricTimeDual
  rw [fderiv_fun_sum (u := Finset.univ) (fun k _ => (hG k).fun_mul (hcomp k)),
    ContinuousLinearMap.sum_apply]
  simp_rw [fderiv_fun_mul (hG _) (hcomp _),ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,hparallel,
    ← nativeChristoffel_metricCompatibility g (0 : Model n) z (model_domain z) a c]
  have hcancel :
      (∑ k : Fin n, (∑ e : Fin n, chartMetric g (0 : Model n) z c e *
        christoffel g (0 : Model n) z e a k) * X z k) =
      ∑ k : Fin n, chartMetric g (0 : Model n) z c k *
        ∑ e : Fin n, christoffel g (0 : Model n) z k a e * X z e := by
    simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have hremain :
      (∑ k : Fin n, (∑ e : Fin n, chartMetric g (0 : Model n) z k e *
        christoffel g (0 : Model n) z e a c) * X z k) =
      ∑ e : Fin n, christoffel g (0 : Model n) z e a c *
        ∑ k : Fin n, chartMetric g (0 : Model n) z e k * X z k := by
    simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro k _
    rw [chartMetric_symmetric g (0 : Model n) z k e]
    ring
  have hsplit : (∑ k : Fin n, X z k *
      ((∑ e : Fin n, chartMetric g (0 : Model n) z k e * christoffel g (0 : Model n) z e a c) +
        ∑ e : Fin n, chartMetric g (0 : Model n) z c e * christoffel g (0 : Model n) z e a k)) =
      (∑ k : Fin n, (∑ e : Fin n, chartMetric g (0 : Model n) z k e *
        christoffel g (0 : Model n) z e a c) * X z k) +
      ∑ k : Fin n, (∑ e : Fin n, chartMetric g (0 : Model n) z c e *
        christoffel g (0 : Model n) z e a k) * X z k := by
    calc
      _ = ∑ k : Fin n,
          ((∑ e : Fin n, chartMetric g (0 : Model n) z k e * christoffel g (0 : Model n) z e a c) * X z k +
            (∑ e : Fin n, chartMetric g (0 : Model n) z c e * christoffel g (0 : Model n) z e a k) * X z k) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := Finset.sum_add_distrib
  simp only [mul_neg,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  rw [hsplit,hcancel,hremain]
  ring

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Pure ordered-slot cancellation. It applies to actual weak partials as
well as smooth tests; the parallel covector identity is consumed exactly. -/
theorem modelWeakTwoDerivative_parallel_smul
    (g : SmoothMetric (n := n) (Model n)) (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (tau : Fin n → Model n → ℝ) (dtau : Fin n → Fin n → Model n → ℝ)
    (v : Fin n → Model n → W) (dv : Fin n → Fin n → Model n → W)
    (z : Model n) (a c d : Fin n)
    (htau : dtau a c z = ∑ e : Fin n, christoffel g (0 : Model n) z e a c * tau e z) :
    modelWeakTwoDerivative g B (fun c d y => tau c y • v d y)
      (fun a c d y => dtau a c y • v d y + tau c y • dv a d y) a c d z =
      tau c z • modelWeakOneDerivative g B v dv a d z := by
  simp only [modelWeakTwoDerivative,modelWeakOneDerivative,modelTwoLower,modelOneLower,
    htau,map_smul,smul_add,smul_sub,Finset.smul_sum,Finset.sum_smul,mul_smul]
  have hswap : (∑ e : Fin n, christoffel g (0 : Model n) z e a d • tau c z • v e z) =
      ∑ e : Fin n, tau c z • christoffel g (0 : Model n) z e a d • v e z := by
    apply Finset.sum_congr rfl
    intro e _
    exact smul_comm _ _ _
  rw [hswap]
  abel

theorem modelTwoDerivative_metricTime_smul
    (g : SmoothMetric (n := n) (Model n)) (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (X : Model n → Model n) (v : Fin n → Model n → W) (z : Model n)
    (hX : ContDiffAt ℝ ∞ X z) (hv : ∀ d, DifferentiableAt ℝ (v d) z)
    (hparallel : ∀ a k : Fin n,
      fderiv ℝ (fun y => X y k) z (EuclideanSpace.basisFun (Fin n) ℝ a) =
        -(∑ e : Fin n, christoffel g (0 : Model n) z k a e * X z e)) (a c d : Fin n) :
    modelTwoDerivative g B (fun c d y => modelMetricTimeDual g X c y • v d y) a c d z =
      modelMetricTimeDual g X c z • modelOneDerivative g B v a d z := by
  have ht := (modelMetricTimeDual_contDiffAt g X z hX c).differentiableAt (by simp)
  unfold modelTwoDerivative
  rw [fderiv_fun_smul ht (hv d)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply]
  have h := modelWeakTwoDerivative_parallel_smul g B (modelMetricTimeDual g X)
    (fun a c y => fderiv ℝ (modelMetricTimeDual g X c) y (EuclideanSpace.basisFun (Fin n) ℝ a))
    v (fun a d y => fderiv ℝ (v d) y (EuclideanSpace.basisFun (Fin n) ℝ a)) z a c d
    (modelMetricTimeDual_parallel g X z hX hparallel a c)
  simpa only [modelWeakTwoDerivative,modelWeakOneDerivative,modelTwoLower,modelOneLower,
    modelOneDerivative,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using h

/-- The original rank-two metric contraction along the metric-dual time
covector is exactly the time contraction in the first ordered slot. -/
theorem modelRankTwo_metricTime_contraction
    (g : SmoothMetric (n := n) (Model n)) (X : Model n → Model n) (z : Model n)
    (u v : Fin n → W) (D Q : Fin n → Fin n → W) :
    (∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
      modelRankTwoGreenWeight g a c b d z *
        (inner ℝ (D a b) (modelMetricTimeDual g X c z • v d)+
          inner ℝ (u b) (modelMetricTimeDual g X c z • Q a d))) =
      ∑ b : Fin n, ∑ d : Fin n, modelScalarGreenWeight g b d z *
        (inner ℝ (∑ a : Fin n, X z a • D a b) (v d)+
          inner ℝ (u b) (∑ a : Fin n, X z a • Q a d)) := by
  have he (a b d : Fin n) :
      (∑ c : Fin n, modelRankTwoGreenWeight g a c b d z *
        (inner ℝ (D a b) (modelMetricTimeDual g X c z • v d)+
          inner ℝ (u b) (modelMetricTimeDual g X c z • Q a d))) =
      modelScalarGreenWeight g b d z * X z a *
        (inner ℝ (D a b) (v d)+inner ℝ (u b) (Q a d)) := by
    simp only [modelRankTwoGreenWeight,modelScalarGreenWeight,real_inner_smul_right]
    calc
      _ = (∑ c : Fin n, modelInverseMetric g z a c * modelMetricTimeDual g X c z) *
          (modelVolumeDensity g z * modelInverseMetric g z b d *
            (inner ℝ (D a b) (v d)+inner ℝ (u b) (Q a d))) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = _ := by rw [modelMetricTimeDual_raised]; ring
  calc
    _ = ∑ b : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ c : Fin n,
        modelRankTwoGreenWeight g a c b d z *
          (inner ℝ (D a b) (modelMetricTimeDual g X c z • v d)+
            inner ℝ (u b) (modelMetricTimeDual g X c z • Q a d)) := by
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

theorem modelTwoTensor_firstSlot_basis
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model n) W) (X Y : Model n) :
    D ![X,Y] = ∑ a : Fin n, X a • D ![EuclideanSpace.basisFun (Fin n) ℝ a,Y] := by
  let L := D.toContinuousLinearMap ![0,Y] 0
  have hh := congrArg L ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr X)
  have he (Z : Model n) : Function.update ![0,Y] 0 Z = ![Z,Y] := by
    funext i
    fin_cases i <;> simp
  simpa [L,EuclideanSpace.basisFun_repr,he] using hh.symm

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open NativeNormalCoverLeviCivita NativeEndParameterGeometry
open ActualSupportedEndSuspension ActualNormalCovariantMaximalWeak ActualNormalTimeLiftGeometry

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface disk) (circle0 : Circle) (side : Bool)
  (anchor : physicalEndOpen S.completion side)

/-- The actual normal time covector is parallel from the original
geometry; the generic cancellation above adds no premise to this caller. -/
theorem actualNormalMetricTimeDual_parallel
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (a c : Fin 4) :
    fderiv ℝ (modelMetricTimeDual (actualAtlasCoverSmoothMetric S hS s)
      (fun y => actualNormalEndFrameExtension S hS s circle0 side anchor y 0) c) z.val
        (EuclideanSpace.basisFun (Fin 4) ℝ a) =
      ∑ e : Fin 4, christoffel (actualAtlasCoverSmoothMetric S hS s) (0 : Model 4) z.val e a c *
        modelMetricTimeDual (actualAtlasCoverSmoothMetric S hS s)
          (fun y => actualNormalEndFrameExtension S hS s circle0 side anchor y 0) e z.val :=
  modelMetricTimeDual_parallel _ _ z.val
    (actualNormalTimeLift_contDiffAt S hS s circle0 side anchor z hztail)
    (actualNormalTimeLift_coordinate_parallel S hS s circle0 side anchor z hztail) a c

#print axioms modelMetricTimeDual_parallel
#print axioms modelWeakTwoDerivative_parallel_smul
#print axioms modelTwoDerivative_metricTime_smul
#print axioms modelRankTwo_metricTime_contraction
#print axioms modelTwoTensor_firstSlot_basis
#print axioms actualNormalMetricTimeDual_parallel
end KnotHolonomy.ContractRevision20261029.ActualParallelTimeTestAlgebra
end
