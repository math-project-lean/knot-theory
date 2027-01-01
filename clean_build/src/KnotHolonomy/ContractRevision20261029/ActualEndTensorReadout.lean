import KnotHolonomy.ContractRevision20261029.ActualWeakEndElectricL2

/-! Actual product-end readout for every original tensor slot. This is
the same original Hilbert frame and literal product tangent frame used by
the electric curvature, including its higher covariant jets. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualEndTensorReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeProductEndTangentBasis NativeProductEndAdjointFrame NativeProductEndSmoothOneForm
open NativeProductEndInverse NativeEndTranslation NativeEndHilbertAlongMap
open NativeEndParameterGeometry NativeOriginalEndNonlinearIntegrability
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.ActualCurvaturePointwiseBound
open KnotHolonomy.ContractRevision20261021.TensorReconstruction

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

def actualEndTensorComponent {r : ℕ} (T : CovariantTensor S.bundle r)
    (z0 : Circle) (side : Bool) (index : Fin r → Fin 4)
    (p : NativeEndProduct K side) : SU2HilbertTrace.HilbertSU2 :=
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
    (T (nativeProductEndPoint S.completion side p)
      (fun j => actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) hp (index j)))

theorem actualEndTensorComponent_sub {r : ℕ} (A B : CovariantTensor S.bundle r)
    (z0 : Circle) (side : Bool) (index : Fin r → Fin 4) :
    actualEndTensorComponent S (A-B) z0 side index =
      actualEndTensorComponent S A z0 side index - actualEndTensorComponent S B z0 side index := by
  funext p
  simp only [actualEndTensorComponent,Pi.sub_apply,ContinuousMultilinearMap.sub_apply,map_sub]

theorem actualEndTensorComponent_norm_le (hS : S.GeometryConditions)
    {r : ℕ} (T : CovariantTensor S.bundle r)
    (z0 : Circle) (side : Bool) (index : Fin r → Fin 4)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    ‖actualEndTensorComponent S T z0 side index p‖ ≤
      ((4^r : ℕ) : ℝ) * ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T
        (nativeProductEndPoint S.completion side p)‖ := by
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  have h := actualProductEndTensor_component_bound S hS T z0 side (p.1.val,p.2) hp ht index
  simpa only [actualEndTensorComponent,LinearIsometryEquiv.norm_map,
    nativeTensorCoefficient_norm_eq_original,nativeProductEndPoint] using h

theorem actualEndTensorComponent_sub_norm_le (hS : S.GeometryConditions)
    {r : ℕ} (A B : CovariantTensor S.bundle r)
    (z0 : Circle) (side : Bool) (index : Fin r → Fin 4)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    ‖actualEndTensorComponent S A z0 side index p - actualEndTensorComponent S B z0 side index p‖ ≤
      ((4^r : ℕ) : ℝ) *
        ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric A
            (nativeProductEndPoint S.completion side p) -
          nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric B
            (nativeProductEndPoint S.completion side p)‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have h := actualEndTensorComponent_norm_le S hS (A-B) z0 side index p ht
  rw [actualEndTensorComponent_sub] at h
  simpa only [nativeTensorCoefficient,weightedTensor_sub,Pi.sub_apply] using h

/-- Every member of the genuine original smooth core has a continuous
actual end readout. No smoothness is asked of a later weak limit. -/
theorem actualEndTensorComponent_continuous (hS : S.GeometryConditions)
    {r : ℕ} (T : CovariantTensor S.bundle r)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (z0 : Circle) (side : Bool) (index : Fin r → Fin 4) :
    Continuous (actualEndTensorComponent S T z0 side index) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  apply continuous_iff_continuousAt.mpr
  intro p
  let f := nativeProductEndPoint S.completion side
  let anchor : physicalEndOpen S.completion side := ⟨f p,⟨(p.1.val,p.2),rfl⟩⟩
  let e (j : Fin r) := actualParallelEndFrame S.completion nu z0 side anchor (index j)
  have hf := nativeProductEndPoint_contMDiff S.completion side p
  have he (j : Fin r) := actualParallelEndFrame_contMDiffAt S.completion nu z0
    side anchor S.metricData hS.metric (index j) (f p) ⟨(p.1.val,p.2),rfl⟩
  have hc := nativeEndTensorCoefficient_along_contMDiffAt S.bundle S.adjoint side T f
    (fun j x => e j (f x)) p ⟨(p.1.val,p.2),rfl⟩ hT hf
    (fun j => (he j).comp p hf)
  apply hc.continuousAt.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro x
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (x.1.val,x.2)).mpr x.1.property
  have hv : (fun j => e j (f x)) =
      (fun j => actualProductEndFrame S.completion nu z0 side (x.1.val,x.2) hp (index j)) := by
    funext j
    exact actualParallelEndFrame_atPoint S.completion nu z0 side anchor x (index j)
  change nativeProductEndHilbertFrame S.bundle side (x.1.val,x.2) hp
    (T (f x) (fun j => actualProductEndFrame S.completion nu z0 side (x.1.val,x.2) hp (index j))) =
    nativeEndHilbertCoefficient S.bundle side (f x) (T (f x) (fun j => e j (f x)))
  rw [hv]
  exact (nativeEndHilbertCoefficient_product S.bundle side (x.1.val,x.2) hp _).symm

#print axioms actualEndTensorComponent_sub_norm_le
#print axioms actualEndTensorComponent_continuous
end KnotHolonomy.ContractRevision20261029.ActualEndTensorReadout
end
