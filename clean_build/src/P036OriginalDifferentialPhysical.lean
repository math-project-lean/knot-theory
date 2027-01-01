import P036OriginalDifferentialCore
import P036OriginalPhysicalActions
import P036OriginalPhysicalSelfDualOutput

/-! Physical values of the unchanged A07 image of the actual original
weighted reference differential. -/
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
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036OriginalDifferentialPhysical
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativePositiveWeights NativeFiniteJets
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalCovariantCore
open KnotHolonomy.P036OriginalPhysicalTrace
open KnotHolonomy.P036OriginalDifferentialCore
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.P036OriginalGlobalNormalization
open KnotHolonomy.P007I13.GaugeTrace
open KnotHolonomy.P036OriginalPhysicalSelfDualOutput
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local notation "Src" => OriginalCore S 1 R1

def weightedInput (w : BaseWeight (originalNativeAtlas S)) (s : Src) : Src :=
  coreEquiv R1.toNativeLinearTransport w s

def weightedFirst (w : BaseWeight (originalNativeAtlas S)) (s : Src) :=
  P036OriginalPhysicalActions.first S (physicalTensor S R1 (weightedInput S R1 w s))
    (physicalTensor_smooth S R1 (weightedInput S R1 w s))

theorem weightedFirst_physical (w : BaseWeight (originalNativeAtlas S)) (s : Src) :
    physicalTensor S R2 (firstCore S hS R1 R2 (weightedInput S R1 w s)) =
      weightedFirst S R1 w s := by
  letI := S.completion.ambientT2
  exact firstCore_physical S hS R1 R2 (weightedInput S R1 w s)

include R2 in
theorem weightedFirst_native (w : BaseWeight (originalNativeAtlas S)) (s : Src)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    pullbackTensor S (weightedFirst S R1 w s) i z =
      orderedCovariantTensor (originalNativeConnection S hS) i
        ((weightedInput S R1 w s).val i) z.val := by
  rw [← weightedFirst_physical S hS R1 R2 w s, pullbackTensor_core,
    firstCore_read S hS R1 R2 _ i z.val z.property.1]

theorem scalar_physical (w : BaseWeight (originalNativeAtlas S)) (s : Src) :
    (Analytic.A07.scalarCore S hS R0 Ra (operatorCore S hS R0 R1 R2 Ra w s)).val.val =
      fun q => (w.val q.val)⁻¹ •
        nativeTensorTraceLast S.metricData.metric (weightedFirst S R1 w s) q := by
  apply tensor_eq_of_nativeRead_center S
  intro q v
  have hv : v = Fin.elim0 := Subsingleton.elim _ _
  subst v
  change nativeRead S (physicalTensor S R0
      (toRaw S R0 Ra (hodge S hS) (operatorCore S hS R0 R1 R2 Ra w s)).1)
      (Sum.inr q) (regularCenterLift S q) Fin.elim0 = _
  rw [physicalTensor_center_read]
  refine (operatorCore_scalar_native S hS R0 R1 R2 Ra w s (Sum.inr q)
    (regularCenter S q) (regularCenter_mem S q)).trans ?_
  have ht := trace_nativeRead S hS (weightedFirst S R1 w s)
    (Sum.inr q) (regularCenterLift S q)
  rw [weightedFirst_native S hS R1 R2 w s] at ht
  change (w.val ((originalNativeAtlas S).projection (Sum.inr q) (regularCenter S q)))⁻¹ •
      metricTrace (originalNativeMetric S hS) (Sum.inr q) (regularCenter S q)
        (orderedCovariantTensor (originalNativeConnection S hS) (Sum.inr q)
          ((weightedInput S R1 w s).val (Sum.inr q)) (regularCenter S q)) = _
  refine (congrArg (fun t : ASDAdjoint.AdjointModel =>
    (w.val ((originalNativeAtlas S).projection (Sum.inr q) (regularCenter S q)))⁻¹ • t)
    ht.symm).trans ?_
  simp only [nativeRead,ContinuousMultilinearMap.smul_apply,map_smul]
  rfl

theorem two_physical (w : BaseWeight (originalNativeAtlas S)) (s : Src) :
    (Analytic.A07.twoCore S hS R0 Ra R2 (operatorCore S hS R0 R1 R2 Ra w s)).val.val =
      fun q => (w.val q.val)⁻¹ •
        nativeTensorSelfDualOutput S.bundle S.metricData.metric (weightedFirst S R1 w s) q := by
  apply tensor_eq_of_nativeRead_center S
  intro q v
  change nativeRead S (physicalTensor S R2
      (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 (hodge S hS)
        (toRaw S R0 Ra (hodge S hS) (operatorCore S hS R0 R1 R2 Ra w s)).2))
      (Sum.inr q) (regularCenterLift S q) v = _
  rw [physicalTensor_nativeRead]
  change (toRaw S R0 Ra (hodge S hS)
      (operatorCore S hS R0 R1 R2 Ra w s)).2.val.val (Sum.inr q) (regularCenter S q) v = _
  have hs := congrArg (fun T : NativeAlternating 4 2 ASDAdjoint.AdjointModel => T v)
    (operatorCore_sd_native S hS R0 R1 R2 Ra w s (Sum.inr q)
      (regularCenter S q) (regularCenter_mem S q))
  have ht := selfDualOutput_weighted_pullbackTensor S hS (fun q => (w.val q.val)⁻¹)
    (weightedFirst S R1 w s) (Sum.inr q) (regularCenterLift S q)
  rw [weightedFirst_native S hS R1 R2 w s] at ht
  exact hs.trans (congrArg (fun T : NativeOrdered 4 2 ASDAdjoint.AdjointModel => T v) ht).symm

#print axioms weightedFirst_physical
#print axioms weightedFirst_native
#print axioms scalar_physical
#print axioms two_physical
end KnotHolonomy.P036OriginalDifferentialPhysical
