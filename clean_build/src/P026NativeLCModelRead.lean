import P026NativeLCOperator
import P026FoundationGG31

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Matrix Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026LC
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020
open NativeEuclideanMetricTensor NativeModelCovariantTensor NativeModelTensorCoefficients
open GC03 GC04

variable {m : ℕ}
abbrev modelCoordinates : Model m ≃L[ℝ] Coord m := EuclideanSpace.equiv (Fin m) ℝ

theorem modelCoordinates_basis (j : Fin m) :
    modelCoordinates (EuclideanSpace.basisFun (Fin m) ℝ j) = axisVector j := by
  ext k
  simp [modelCoordinates,EuclideanSpace.basisFun_apply,axisVector,Pi.single_apply]

theorem modelCoordinates_symm_axis (j : Fin m) :
    modelCoordinates.symm (axisVector j) = EuclideanSpace.basisFun (Fin m) ℝ j := by
  apply modelCoordinates.injective
  rw [ContinuousLinearEquiv.apply_symm_apply,modelCoordinates_basis]

theorem chartMetric_model (h : SmoothMetric (n:=m) (Model m)) (z : Model m) (i j : Fin m) :
    CovariantSobolev.chartMetric h 0 z i j = actualEuclideanMetricTensor h z
      (EuclideanSpace.basisFun (Fin m) ℝ i) (EuclideanSpace.basisFun (Fin m) ℝ j) := by
  simp [CovariantSobolev.chartMetric,chartFrame,extChartAt_model_space_eq_id,
    mfderiv_id,actualEuclideanMetricTensor]

def modelMatrix (h : SmoothMetric (n:=m) (Model m)) (q : Coord m) : Mat m :=
  CovariantSobolev.chartMetric h 0 (modelCoordinates.symm q)

theorem modelMatrix_tensor (h : SmoothMetric (n:=m) (Model m)) (q : Coord m) :
    modelMatrix h q = tensorMatrix ((actualEuclideanMetricTensor h (modelCoordinates.symm q)).bilinearComp
      modelCoordinates.symm.toContinuousLinearMap modelCoordinates.symm.toContinuousLinearMap) := by
  ext i j
  change CovariantSobolev.chartMetric h 0 (modelCoordinates.symm q) i j =
    actualEuclideanMetricTensor h (modelCoordinates.symm q)
      (modelCoordinates.symm (axisVector i)) (modelCoordinates.symm (axisVector j))
  rw [modelCoordinates_symm_axis,modelCoordinates_symm_axis,chartMetric_model]

theorem modelMatrix_smooth (h : SmoothMetric (n:=m) (Model m)) (i j : Fin m) :
    ContDiff ℝ ∞ (fun q => modelMatrix h q i j) := by
  have hs := (actualEuclideanMetricTensor_contDiff h).comp modelCoordinates.symm.contDiff
  simpa only [modelMatrix,chartMetric_model,Function.comp_apply] using
    (hs.clm_apply contDiff_const).clm_apply contDiff_const

theorem modelMatrix_partial (h : SmoothMetric (n:=m) (Model m)) (q : Coord m) (i j k : Fin m) :
    metricPartial (modelMatrix h) q i j k =
      fderiv ℝ (fun z => CovariantSobolev.chartMetric h 0 z j k) (modelCoordinates.symm q)
        (EuclideanSpace.basisFun (Fin m) ℝ i) := by
  have hs : DifferentiableAt ℝ (fun z => CovariantSobolev.chartMetric h 0 z j k)
      (modelCoordinates.symm q) := by
    simp only [chartMetric_model]
    exact (((actualEuclideanMetricTensor_contDiff h).clm_apply contDiff_const
      ).clm_apply contDiff_const).contDiffAt.differentiableAt (by simp)
  rw [metricPartial]
  change fderiv ℝ ((fun z => CovariantSobolev.chartMetric h 0 z j k) ∘ modelCoordinates.symm) q
    (axisVector i) = _
  rw [fderiv_comp q hs modelCoordinates.symm.differentiableAt,
    ContinuousLinearEquiv.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    modelCoordinates_symm_axis]

theorem modelMatrix_christoffel (h : SmoothMetric (n:=m) (Model m))
    (q : Coord m) (k i j : Fin m) :
    GC03.christoffel (modelMatrix h) q k i j =
      CovariantSobolev.christoffel h 0 (modelCoordinates.symm q) k i j := by
  simp only [GC03.christoffel,CovariantSobolev.christoffel,modelMatrix_partial,modelMatrix,one_div]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have he : (fun z => CovariantSobolev.chartMetric h 0 z l i) =
      fun z => CovariantSobolev.chartMetric h 0 z i l :=
    by
      funext z
      rw [chartMetric_model,chartMetric_model]
      exact h.symmetric z _ _
  rw [he]

theorem coordinateLC_congr_of_eventuallyEq {g h : MetricCoeff m} (q : Coord m)
    (he : g =ᶠ[𝓝 q] h) : coordinateLC g q = coordinateLC h q := by
  have hp : metricPartial g q = metricPartial h q := by
    funext i j k
    have he' : (fun z => g z j k) =ᶠ[𝓝 q] (fun z => h z j k) :=
      he.mono fun z hz => congrFun (congrFun hz j) k
    exact congrArg (fun L : Coord m →L[ℝ] ℝ => L (axisVector i)) he'.fderiv_eq
  rw [coordinateLC,coordinateLC,hp,he.self_of_nhds]

theorem coordinateLC_basis (g : MetricCoeff m) (q : Coord m) (k i j : Fin m) :
    coordinateLC g q (axisVector i) (axisVector j) k = GC03.christoffel g q k i j := by
  rw [coordinateLC_apply,bilinearContract,Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simpa [axisVector] using connection_readback g q k i j
  · intro c _hc hci
    simp [axisVector,Pi.single_apply,hci]
  · simp

universe u
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M) (g : NativeMetricData A)

theorem coordinateMetric_model_germ (i : A.Chart) (z : A.Model)
    (h : SmoothMetric (n:=A.dimension) A.Model)
    (he : g.tensor i =ᶠ[𝓝 z] actualEuclideanMetricTensor h) :
    coordinateMetric A g i =ᶠ[𝓝 (coordinates A z)] modelMatrix h := by
  have hnear := he.comp_tendsto ((coordinates A).symm.continuousAt.tendsto)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hnear
  filter_upwards [hnear] with q hq
  dsimp only [Function.comp_def] at hq
  rw [modelMatrix_tensor]
  change tensorMatrix ((g.tensor i ((coordinates A).symm q)).bilinearComp _ _) = _
  rw [hq]

theorem nativeLC_model_basis_coordinates (i : A.Chart) (z : A.Model)
    (h : SmoothMetric (n:=A.dimension) A.Model)
    (he : g.tensor i =ᶠ[𝓝 z] actualEuclideanMetricTensor h) (k j l : Fin A.dimension) :
    coordinates A (nativeLC A g i z
      (EuclideanSpace.basisFun (Fin A.dimension) ℝ j)
      (EuclideanSpace.basisFun (Fin A.dimension) ℝ l)) k =
      CovariantSobolev.christoffel h 0 z k j l := by
  rw [nativeLC_apply,ContinuousLinearEquiv.apply_symm_apply]
  change coordinateLC (coordinateMetric A g i) (coordinates A z)
    (modelCoordinates (EuclideanSpace.basisFun (Fin A.dimension) ℝ j))
    (modelCoordinates (EuclideanSpace.basisFun (Fin A.dimension) ℝ l)) k = _
  rw [modelCoordinates_basis,modelCoordinates_basis,
    coordinateLC_congr_of_eventuallyEq _ (coordinateMetric_model_germ A g i z h he),
    coordinateLC_basis,modelMatrix_christoffel]
  simp only [modelCoordinates,coordinates,ContinuousLinearEquiv.symm_apply_apply]

#print axioms modelMatrix_christoffel
#print axioms nativeLC_model_basis_coordinates
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026LC
