import P026LCModelTensor

set_option maxHeartbeats 8000000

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

theorem modelMatrix_posDef (h : SmoothMetric (n:=m) (Model m)) (q : Coord m) :
    (modelMatrix h q).PosDef := by
  rw [modelMatrix_tensor]
  apply tensorMatrix_posDef
  · intro v w
    exact h.symmetric _ _ _
  · intro v hv
    apply actualEuclideanMetricTensor_positive
    intro he
    apply hv
    simpa using congrArg modelCoordinates he

theorem modelMatrix_symmetric (h : SmoothMetric (n:=m) (Model m)) (q : Coord m) :
    (modelMatrix h q).transpose = modelMatrix h q := by
  ext i j
  change CovariantSobolev.chartMetric h 0 (modelCoordinates.symm q) j i =
    CovariantSobolev.chartMetric h 0 (modelCoordinates.symm q) i j
  rw [chartMetric_model,chartMetric_model]
  exact h.symmetric _ _ _

universe u
variable {X : Type u} [TopologicalSpace X] (A : NativeAtlasData X) (g : NativeMetricData A)

/-- Internal conversion of the true fixed native linear gauge. -/
def modelCoordinateChange (r : A.Model ≃L[ℝ] A.Model) : Coord A.dimension ≃L[ℝ] Coord A.dimension :=
  (coordinates A).symm.trans (r.trans (coordinates A))

theorem modelCoordinateChange_apply (r : A.Model ≃L[ℝ] A.Model) (q : Coord A.dimension) :
    modelCoordinateChange A r q = coordinates A (r ((coordinates A).symm q)) := rfl

/-- The metric pullback germ is actual tensor equality, not an LC law. -/
def modelLinearMetricOverlap (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
    (h : SmoothMetric (n:=A.dimension) A.Model) (r : A.Model ≃L[ℝ] A.Model)
    (he : ∀ᶠ y in 𝓝 z, ∀ v w : A.Model,
      g.tensor i y v w = actualEuclideanMetricTensor h (r y) (r v) (r w)) :
    MetricOverlapAt (coordinateMetric A g i) (modelMatrix h) (modelCoordinateChange A r) (coordinates A z) where
  smooth := (modelCoordinateChange A r).contDiff.contDiffAt
  source_entries := fun j k => (coordinateMetric_smoothAt A g i (coordinates A z)
    (by simpa using hz) j k).differentiableAt (by simp)
  target_entries := fun j k => (modelMatrix_smooth h j k).contDiffAt.differentiableAt (by simp)
  source_det := (coordinateMetric_posDef A g i (coordinates A z) (by simpa using hz)).det_pos.ne'
  target_det := (modelMatrix_posDef h _).det_pos.ne'
  target_symmetric := Filter.Eventually.of_forall (modelMatrix_symmetric h)
  pull := by
    have ht : Tendsto (coordinates A).symm (𝓝 (coordinates A z)) (𝓝 z) := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using
        ((coordinates A).symm.continuousAt (x := coordinates A z)).tendsto
    have hnear := ht.eventually he
    filter_upwards [hnear] with q hq
    let f := modelCoordinateChange A r
    rw [modelMatrix_tensor]
    have hh := tensorMatrix_covariant
      (coordinateTensor A g i q)
      ((actualEuclideanMetricTensor h (modelCoordinates.symm (f q))).bilinearComp
        modelCoordinates.symm.toContinuousLinearMap modelCoordinates.symm.toContinuousLinearMap)
      f.toContinuousLinearMap (by
        intro v w
        change actualEuclideanMetricTensor h ((coordinates A).symm (f q))
          ((coordinates A).symm (f v)) ((coordinates A).symm (f w)) =
          g.tensor i ((coordinates A).symm q) ((coordinates A).symm v) ((coordinates A).symm w)
        simp only [f,modelCoordinateChange_apply,ContinuousLinearEquiv.symm_apply_apply]
        exact (hq _ _).symm)
    have hj : jac (modelCoordinateChange A r) q =
        Matrix.of (fun k j => f (axisVector j) k) := by
      ext k j
      change fderiv ℝ (f : Coord A.dimension → Coord A.dimension) q (axisVector j) k =
        f (axisVector j) k
      rw [f.fderiv]
      rfl
    rw [hj]
    exact hh.symm


/-- Actual full two-slot LC change under the retained normalized gauge. -/
theorem nativeLC_linear_original (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
    (h : SmoothMetric (n:=A.dimension) A.Model) (r : A.Model ≃L[ℝ] A.Model)
    (he : ∀ᶠ y in 𝓝 z, ∀ v w : A.Model,
      g.tensor i y v w = actualEuclideanMetricTensor h (r y) (r v) (r w))
    (v w : A.Model) :
    r (nativeLC A g i z v w) = modelLC h (r z) (r v) (r w) := by
  let f := modelCoordinateChange A r
  have H := coordinateLC_change (modelLinearMetricOverlap A g i z hz h r he)
    (coordinates A v) (coordinates A w)
  have hdf : fderiv ℝ (f : Coord A.dimension → Coord A.dimension) =
      fun _ => f.toContinuousLinearMap := funext (fun q => f.fderiv)
  change fderiv ℝ (f : Coord A.dimension → Coord A.dimension) (coordinates A z)
      (coordinateLC (coordinateMetric A g i) (coordinates A z) (coordinates A v) (coordinates A w)) =
    fderiv ℝ (fderiv ℝ (f : Coord A.dimension → Coord A.dimension)) (coordinates A z)
      (coordinates A v) (coordinates A w) +
    coordinateLC (modelMatrix h) (f (coordinates A z))
      (fderiv ℝ (f : Coord A.dimension → Coord A.dimension) (coordinates A z) (coordinates A v))
      (fderiv ℝ (f : Coord A.dimension → Coord A.dimension) (coordinates A z) (coordinates A w)) at H
  rw [hdf,fderiv_const_apply] at H
  simp only [_root_.zero_apply,zero_add,ContinuousLinearEquiv.coe_coe] at H
  apply (coordinates A).injective
  simpa only [nativeLC_apply,modelLC_apply,f,modelCoordinateChange_apply,
    ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.symm_apply_apply,
    coordinates,modelCoordinates] using H

#print axioms nativeLC_linear_original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026LC
