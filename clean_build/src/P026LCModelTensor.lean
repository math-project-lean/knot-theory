import P026NativeLCModelRead
import P026NativeTensorOperator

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
open GC03 GC04 P026TensorAllSlots
variable {m : ℕ}

/-- The same LC formula on an original globally smooth Euclidean metric. -/
def modelLC (h : SmoothMetric (n:=m) (Model m)) (z : Model m) :
    Model m →L[ℝ] Model m →L[ℝ] Model m :=
  (ContinuousLinearMap.compL ℝ (Model m) (Coord m) (Model m)
    modelCoordinates.symm.toContinuousLinearMap).comp
      ((coordinateLC (modelMatrix h) (modelCoordinates z)).bilinearComp
        modelCoordinates.toContinuousLinearMap modelCoordinates.toContinuousLinearMap)

theorem modelLC_apply (h : SmoothMetric (n:=m) (Model m)) (z v w : Model m) :
    modelLC h z v w = modelCoordinates.symm
      (coordinateLC (modelMatrix h) (modelCoordinates z) (modelCoordinates v) (modelCoordinates w)) := rfl

theorem modelLC_basis_coordinates (h : SmoothMetric (n:=m) (Model m))
    (z : Model m) (k i j : Fin m) :
    modelCoordinates (modelLC h z (EuclideanSpace.basisFun (Fin m) ℝ i)
      (EuclideanSpace.basisFun (Fin m) ℝ j)) k = CovariantSobolev.christoffel h 0 z k i j := by
  rw [modelLC_apply,ContinuousLinearEquiv.apply_symm_apply,modelCoordinates_basis,
    modelCoordinates_basis,coordinateLC_basis,modelMatrix_christoffel,
    ContinuousLinearEquiv.symm_apply_apply]

theorem modelLC_basis (h : SmoothMetric (n:=m) (Model m)) (z : Model m) (i j : Fin m) :
    modelLC h z (EuclideanSpace.basisFun (Fin m) ℝ i) (EuclideanSpace.basisFun (Fin m) ℝ j) =
      ∑ k, CovariantSobolev.christoffel h 0 z k i j • EuclideanSpace.basisFun (Fin m) ℝ k := by
  apply modelCoordinates.injective
  ext l
  rw [modelLC_basis_coordinates]
  simp [map_sum,map_smul,modelCoordinates_basis,axisVector,Finset.sum_apply,Pi.single_apply]

universe v
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The all-slot LC operator is literally the original native tensor
operator in its original Euclidean chart, not merely an abstract connection. -/
theorem modelTensor_eq_original {r : ℕ} (h : SmoothMetric (n:=m) (Model m))
    (C : Model m → Model m →L[ℝ] V →L[ℝ] V) (s : Model m → Tensor r (Model m) V)
    (z : Model m) : derivative (modelLC h) C s z = actualModelCovariantTensor h C s z := by
  apply actualModelTensor_ext_basis
  intro index
  rw [derivative_apply,actualModelCovariantTensor_basis]
  congr 1
  apply Finset.sum_congr rfl
  intro slot _
  rw [modelLC_basis]
  change (s z).toMultilinearMap (Function.update
      (fun j => EuclideanSpace.basisFun (Fin m) ℝ (index j.succ)) slot
      (∑ k, CovariantSobolev.christoffel h 0 z k (index 0) (index slot.succ) •
        EuclideanSpace.basisFun (Fin m) ℝ k)) = _
  rw [MultilinearMap.map_update_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [MultilinearMap.map_update_smul]
  congr 1
  apply congrArg (s z)
  funext j
  by_cases hj : j = slot
  · subst j; simp
  · simp [Function.update_of_ne hj]

universe u
variable {X : Type u} [TopologicalSpace X] (A : NativeAtlasData X) (g : NativeMetricData A)

theorem nativeLC_eq_modelLC (i : A.Chart) (z : A.Model)
    (h : SmoothMetric (n:=A.dimension) A.Model)
    (he : g.tensor i =ᶠ[𝓝 z] actualEuclideanMetricTensor h) :
    nativeLC A g i z = modelLC h z := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [nativeLC_apply,modelLC_apply]
  exact congrArg (fun L : Coord A.dimension →L[ℝ] Coord A.dimension →L[ℝ] Coord A.dimension =>
    (coordinates A).symm (L (coordinates A v) (coordinates A w)))
    (coordinateLC_congr_of_eventuallyEq _ (coordinateMetric_model_germ A g i z h he))

theorem nativeTensor_eq_original {r : ℕ} (i : A.Chart) (z : A.Model)
    (h : SmoothMetric (n:=A.dimension) A.Model)
    (he : g.tensor i =ᶠ[𝓝 z] actualEuclideanMetricTensor h)
    (C : A.Model → A.Model →L[ℝ] V →L[ℝ] V) (s : A.Model → Tensor r A.Model V) :
    derivative (nativeLC A g i) C s z = actualModelCovariantTensor h C s z := by
  rw [← modelTensor_eq_original]
  ext b
  simp only [derivative_apply,nativeLC_eq_modelLC A g i z h he]

#print axioms modelTensor_eq_original
#print axioms nativeTensor_eq_original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026LC
