import P036OriginalPhysicalFiniteCore
import P053N12RawTargetOriginalNativeHodgeInvolution
import I13OriginalGaugeTrace

/-! Exact physical trace in the same native tangent and colour frames.
The old trace-in-basis theorem is applied to the actual pulled-forward
Euclidean basis; no choice of physical frame is replaced. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.P036OriginalPhysicalTrace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeInvolution
open KnotHolonomy.P007I13.GaugeTrace
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceCoordinates
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def pullbackTensor {p : ℕ} (T : ASDAdjoint.CovariantTensor S.bundle p)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    NativeOrdered 4 p ASDAdjoint.AdjointModel :=
  (originalNativeFrame S i z).toContinuousLinearMap.compContinuousMultilinearMap
    ((T (originalNativePoint S i z)).compContinuousLinearMap
      (fun _ => originalNativeTangent S i z))

@[simp] theorem pullbackTensor_apply {p : ℕ} (T : ASDAdjoint.CovariantTensor S.bundle p)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) (v : Fin p → Model 4) :
    pullbackTensor S T i z v = nativeRead S T i z v := rfl

theorem pullbackTensor_core {p : ℕ}
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) p) (s : OriginalCore S p R)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    pullbackTensor S (physicalTensor S R s) i z = s.val i z.val := by
  apply ContinuousMultilinearMap.ext
  intro v
  exact physicalTensor_nativeRead S R s i z v

theorem trace_nativeRead (hS : S.GeometryConditions)
    (T : ASDAdjoint.CovariantTensor S.bundle 2)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    nativeRead S (nativeTensorTraceLast S.metricData.metric T) i z Fin.elim0 =
      metricTrace (originalNativeMetric S hS) i z.val (pullbackTensor S T i z) := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let L := nativeTangentEquiv S i z
  let b := e.map L.toLinearEquiv
  have hg : LinearMap.BilinForm.toMatrix b
      (actualMetricBilinear S.metricData.metric (originalNativePoint S i z)) =
      metricGram e ((originalNativeMetric S hS).tensor i z.val) := by
    ext j k
    simp only [LinearMap.BilinForm.toMatrix_apply, Module.Basis.map_apply,
      actualMetricBilinear, metricGram]
    change S.metricData.metric.tensor (originalNativePoint S i z) (L (e j)) (L (e k)) =
      (originalNativeMetric S hS).tensor i z.val (e j) (e k)
    dsimp only [L]
    rw [nativeTangentEquiv_apply, nativeTangentEquiv_apply]
    exact (originalNativeMetricTensor_eq_original S hS i z (e j) (e k)).symm
  have hv (j k : Fin 4) :
      originalNativeFrame S i z
        (T (originalNativePoint S i z) (Fin.snoc (Fin.snoc Fin.elim0 (b j)) (b k))) =
      pullbackTensor S T i z ![e j,e k] := by
    change originalNativeFrame S i z _ = originalNativeFrame S i z _
    apply congrArg (originalNativeFrame S i z)
    apply congrArg (T (originalNativePoint S i z))
    funext a
    fin_cases a
    · change L (e j) = originalNativeTangent S i z (e j)
      exact nativeTangentEquiv_apply S i z (e j)
    · change L (e k) = originalNativeTangent S i z (e k)
      exact nativeTangentEquiv_apply S i z (e k)
  have ht := nativeTensorTraceLast_in_basis S.metricData.metric T
    (originalNativePoint S i z) b Fin.elim0
  have ht' : nativeRead S (nativeTensorTraceLast S.metricData.metric T) i z Fin.elim0 =
      originalNativeFrame S i z
        (∑ j, ∑ k, (metricGram e ((originalNativeMetric S hS).tensor i z.val))⁻¹ j k •
          T (originalNativePoint S i z) (Fin.snoc (Fin.snoc Fin.elim0 (b j)) (b k))) := by
    change originalNativeFrame S i z _ = _
    apply congrArg (originalNativeFrame S i z)
    have he : (fun j : Fin 0 => originalNativeTangent S i z (Fin.elim0 j)) =
        Fin.elim0 := Subsingleton.elim _ _
    rw [he]
    simpa only [hg] using ht
  rw [ht', metricTrace_inverseGram (originalNativeMetric S hS) i z.val z.property.1]
  simp only [map_sum,map_smul,hv,e]
  rfl

#print axioms pullbackTensor_core
#print axioms trace_nativeRead
end KnotHolonomy.P036OriginalPhysicalTrace
