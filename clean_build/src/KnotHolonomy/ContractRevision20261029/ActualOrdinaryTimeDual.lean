import KnotHolonomy.ContractRevision20261029.ActualOrdinaryEndFrame
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryGreenLowerCoefficients

/-! The actual metric dual of the original time field in an ordinary
chart. Parallelness is derived directly from original metric compatibility
and the physical parallel-time theorem; the variable chart time vector
is retained. No new coordinate field or off-chart metric is selected. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryTimeDual
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open ActualOrdinaryRankTwoGreen ActualOrdinaryRankTwoIntegration

section Geometry
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

def ordinaryMetricVectorDual (g : SmoothMetric (n := n) M) (q : M)
    (X : VectorField (n := n) (M := M)) (c : Fin n) (z : Model n) : ℝ :=
  g.tensor ((extChartAt (𝓡 n) q).symm z) (X ((extChartAt (𝓡 n) q).symm z)) (chartFrame q z c)

theorem ordinaryMetricVectorDual_contDiffAt
    (g : SmoothMetric (n := n) M) (q : M) (X : VectorField (n := n) (M := M))
    (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) q).target)
    (hX : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
      (fun x => (⟨x,X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))
        ((extChartAt (𝓡 n) q).symm z)) (c : Fin n) :
    ContDiffAt ℝ ∞ (ordinaryMetricVectorDual g q X c) z := by
  let x := (extChartAt (𝓡 n) q).symm z
  let f := fun y => g.tensor y (X y) (nativeFixedChartField q c y)
  have hx : x ∈ (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).baseSet := by
    simpa only [x,TangentBundle.trivializationAt_baseSet,extChartAt_source] using
      (extChartAt (𝓡 n) q).map_target hz
  have hf := nativeMetricPair_contMDiffAt g X (nativeFixedChartField q c) x hX
    (nativeFixedChartField_contMDiffAt q c x hx)
  have hh := nativeScalar_chart_pullback_contDiffAt q x ((extChartAt (𝓡 n) q).map_target hz) f hf
  have hxz : extChartAt (𝓡 n) q x=z := (extChartAt (𝓡 n) q).right_inv hz
  rw [hxz] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_target q).mem_nhds hz] with w hw
  dsimp only [ordinaryMetricVectorDual,Function.comp_def,f]
  rw [nativeFixedChartField_on_chart q w hw c]

theorem ordinaryMetricVectorDual_derivative_of_parallel
    (g : SmoothMetric (n := n) M) (q : M) (X : VectorField (n := n) (M := M))
    (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) q).target)
    (hX : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
      (fun x => (⟨x,X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))
        ((extChartAt (𝓡 n) q).symm z))
    (hpar : ∀ a : Fin n, leviCivitaFormula g X (nativeFixedChartField q a)
      ((extChartAt (𝓡 n) q).symm z)=0) (a c : Fin n) :
    fderiv ℝ (ordinaryMetricVectorDual g q X c) z (EuclideanSpace.basisFun (Fin n) ℝ a) =
      ∑ e : Fin n, christoffel g q z e a c * ordinaryMetricVectorDual g q X e z := by
  let x := (extChartAt (𝓡 n) q).symm z
  let f := fun y => g.tensor y (X y) (nativeFixedChartField q c y)
  have hx : x ∈ (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).baseSet := by
    simpa only [x,TangentBundle.trivializationAt_baseSet,extChartAt_source] using
      (extChartAt (𝓡 n) q).map_target hz
  have hfield := nativeFixedChartField_contMDiffAt q c x hx
  have hf := nativeMetricPair_contMDiffAt g X (nativeFixedChartField q c) x hX hfield
  have he : (fun w => f ((extChartAt (𝓡 n) q).symm w)) =ᶠ[𝓝 z]
      ordinaryMetricVectorDual g q X c := by
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds hz] with w hw
    dsimp only [f,ordinaryMetricVectorDual]
    rw [nativeFixedChartField_on_chart q w hw c]
  have hd := nativeScalarChartDerivative q z hz f (hf.mdifferentiableAt (by simp)) a
  rw [he.fderiv_eq] at hd
  rw [hd,← nativeFixedChartField_on_chart q z hz a]
  have hm := nativeLeviCivita_metricCompatibility g x (nativeFixedChartField q a) X
    (nativeFixedChartField q c) hX hfield
  change mvfderiv (𝓡 n) f x (nativeFixedChartField q a x) = _ at hm
  rw [hm,hpar a,map_zero,ContinuousLinearMap.zero_apply,zero_add,
    nativeLeviCivita_fixedChartFields g q z hz a c]
  simp only [map_sum,map_smul,smul_eq_mul,ordinaryMetricVectorDual,x]

theorem ordinaryMetricVectorDual_raise
    (g : SmoothMetric (n := n) M) (q : M) (X : VectorField (n := n) (M := M))
    (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) q).target) (a : Fin n) :
    (∑ c : Fin n, ordinaryInverseMetric g q z a c * ordinaryMetricVectorDual g q X c z) =
      chartVector q X z a := by
  have he (c : Fin n) : ordinaryMetricVectorDual g q X c z =
      ∑ j : Fin n, chartVector q X z j * chartMetric g q z c j := by
    unfold ordinaryMetricVectorDual
    rw [vector_eq_chartFrame_sum q X z hz]
    simp only [map_sum,ContinuousLinearMap.sum_apply,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [g.symmetric]
    rfl
  have hHG : ordinaryInverseMetric g q z*chartMetric g q z=1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (actualChartMetric_det_pos g q z hz).ne')
  simp only [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j : Fin n, (ordinaryInverseMetric g q z*chartMetric g q z) a j * chartVector q X z j := by
      simp only [Matrix.mul_apply,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = _ := by
      rw [hHG]
      simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
end Geometry

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open ActualSupportedEndSuspension ActualOrdinaryEndFrame

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

def actualOrdinaryTimeDual (q : ASDGeometry.Complement S.completion) (c : Fin 4) (z : Model 4) : ℝ :=
  ordinaryMetricVectorDual S.metricData.metric q
    (actualParallelEndFrame S.completion nu circle0 side anchor 0) c z

include hS in
theorem actualOrdinaryTimeDual_contDiffAt
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) q).target)
    (hztail : (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side) (c : Fin 4) :
    ContDiffAt ℝ ∞ (actualOrdinaryTimeDual S circle0 side anchor q c) z := by
  have hx : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side := by
    obtain ⟨p,ht,hp⟩ := hztail
    rw [← hp]
    exact ⟨(p.1.val,p.2),rfl⟩
  exact ordinaryMetricVectorDual_contDiffAt S.metricData.metric q _ z hz
    (actualParallelEndFrame_contMDiffAt S.completion nu circle0 side anchor S.metricData hS.metric 0 _ hx) c

include hS in
theorem actualOrdinaryTimeDual_parallel
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) q).target)
    (hztail : (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side) (a c : Fin 4) :
    fderiv ℝ (actualOrdinaryTimeDual S circle0 side anchor q c) z (EuclideanSpace.basisFun (Fin 4) ℝ a) =
      ∑ e : Fin 4, christoffel S.metricData.metric q z e a c * actualOrdinaryTimeDual S circle0 side anchor q e z := by
  have hx : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side := by
    obtain ⟨p,ht,hp⟩ := hztail
    rw [← hp]
    exact ⟨(p.1.val,p.2),rfl⟩
  apply ordinaryMetricVectorDual_derivative_of_parallel S.metricData.metric q _ z hz
    (actualParallelEndFrame_contMDiffAt S.completion nu circle0 side anchor S.metricData hS.metric 0 _ hx)
  intro d
  obtain ⟨p,ht,hp⟩ := hztail
  rw [← hp]
  exact actualOutwardTime_parallel S.completion nu circle0 side anchor S.metricData hS.metric p ht
    (nativeFixedChartField q d)

theorem actualOrdinaryTimeDual_raise
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) q).target) (a : Fin 4) :
    (∑ c : Fin 4, ordinaryInverseMetric S.metricData.metric q z a c *
      actualOrdinaryTimeDual S circle0 side anchor q c z) =
      actualOrdinaryEndFrame S circle0 side anchor q z 0 a :=
  ordinaryMetricVectorDual_raise S.metricData.metric q _ z hz a

#print axioms ordinaryMetricVectorDual_derivative_of_parallel
#print axioms ordinaryMetricVectorDual_raise
#print axioms actualOrdinaryTimeDual_contDiffAt
#print axioms actualOrdinaryTimeDual_parallel
#print axioms actualOrdinaryTimeDual_raise
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryTimeDual
end
