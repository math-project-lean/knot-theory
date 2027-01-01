import P036OriginalPhysicalTrace
import P053N12RawTargetOriginalNativeHodgeData
import I13OriginalOperatorNormalization

/-! Literal native readback of the original physical exterior and
self-dual outputs. Unaveraged alternation and the actual Hodge projection
are each applied once, and pointwise scalar weights commute exactly. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036OriginalPhysicalSelfDualOutput
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.P036OriginalNativeHodgeOperator
open KnotHolonomy.P036OriginalPhysicalTrace
open NativeInvariantSmoothing
open KnotHolonomy.P007I13.OperatorNormalization
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem nativeFormAt_add (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i)
    (F G : TangentSpace (𝓡 4) (originalNativePoint S i z) [⋀^Fin 2]→L[ℝ]
      ASDAdjoint.Fiber S.bundle (originalNativePoint S i z)) :
    nativeFormAt S i z (F+G) = nativeFormAt S i z F + nativeFormAt S i z G := by
  apply ContinuousAlternatingMap.ext
  intro v
  exact map_add (originalNativeFrame S i z) _ _

theorem nativeFormAt_smul (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i)
    (c : ℝ) (F : TangentSpace (𝓡 4) (originalNativePoint S i z) [⋀^Fin 2]→L[ℝ]
      ASDAdjoint.Fiber S.bundle (originalNativePoint S i z)) :
    nativeFormAt S i z (c • F) = c • nativeFormAt S i z F := by
  apply ContinuousAlternatingMap.ext
  intro v
  exact map_smul (originalNativeFrame S i z) c _

/-- The original physical antisymmetric derivative is exactly the original
I13 unaveraged rank-two alternation in the same native frame. -/
theorem exterior_nativeFormAt (T : ASDAdjoint.CovariantTensor S.bundle 2)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    nativeFormAt S i z (nativeTensorExteriorOutput S.bundle T (originalNativePoint S i z)) =
      realAlternationLinear 4 2 ASDAdjoint.AdjointModel (pullbackTensor S T i z) := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hv, realAlternationLinear_two]
  let q := originalNativePoint S i z
  let L := originalNativeTangent S i z
  let fr := originalNativeFrame S i z
  change fr (T q (fun j => L (![v 0,v 1] j)) -
      T q (fun j => L (![v 0,v 1] (Equiv.swap (0 : Fin 2) 1 j)))) =
    fr (T q (fun j => L (![v 0,v 1] j))) - fr (T q (fun j => L (![v 1,v 0] j)))
  rw [map_sub]
  have hs : (fun j => L (![v 0,v 1] (Equiv.swap (0 : Fin 2) 1 j))) =
      (fun j => L (![v 1,v 0] j)) := by
    funext j
    fin_cases j <;> rfl
  rw [hs]

theorem selfDualPart_nativeFormAt (hS : S.GeometryConditions)
    (F : ASDClosedGraph.TwoForm S.bundle) (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) :
    nativeFormAt S i z
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F (originalNativePoint S i z)) =
      nativeSelfDualProjection (originalNativeAtlas S) (OriginalNativeColour S)
        (KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS) i z.val
        (nativeFormAt S i z (F (originalNativePoint S i z))) := by
  change nativeFormAt S i z ((1 / 2 : ℝ) • (F (originalNativePoint S i z) +
      ASDGeometry.hodgeAt S.completion S.metricData.metric (originalNativePoint S i z)
        (F (originalNativePoint S i z)))) =
    (1 / 2 : ℝ) • (nativeFormAt S i z (F (originalNativePoint S i z)) +
      star S i z.val (nativeFormAt S i z (F (originalNativePoint S i z))))
  rw [nativeFormAt_smul, nativeFormAt_add, star_actualHodge S hS]

theorem selfDualExterior_nativeFormAt (hS : S.GeometryConditions)
    (T : ASDAdjoint.CovariantTensor S.bundle 2) (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) :
    nativeFormAt S i z
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
          (nativeTensorExteriorOutput S.bundle T) (originalNativePoint S i z)) =
      nativeSelfDualProjection (originalNativeAtlas S) (OriginalNativeColour S)
        (KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS) i z.val
        (realAlternationLinear 4 2 ASDAdjoint.AdjointModel (pullbackTensor S T i z)) := by
  rw [selfDualPart_nativeFormAt S hS, exterior_nativeFormAt]

theorem selfDualExterior_weighted_nativeFormAt (hS : S.GeometryConditions)
    (c : ASDGeometry.Complement S.completion → ℝ)
    (T : ASDAdjoint.CovariantTensor S.bundle 2) (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) :
    nativeFormAt S i z
        (c (originalNativePoint S i z) • ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
          (nativeTensorExteriorOutput S.bundle T) (originalNativePoint S i z)) =
      c (originalNativePoint S i z) •
        nativeSelfDualProjection (originalNativeAtlas S) (OriginalNativeColour S)
          (KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS) i z.val
          (realAlternationLinear 4 2 ASDAdjoint.AdjointModel (pullbackTensor S T i z)) := by
  rw [nativeFormAt_smul, selfDualExterior_nativeFormAt S hS]

theorem pullbackTensor_weighted {p : ℕ}
    (c : ASDGeometry.Complement S.completion → ℝ)
    (T : ASDAdjoint.CovariantTensor S.bundle p) (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) :
    pullbackTensor S (fun q => c q • T q) i z =
      c (originalNativePoint S i z) • pullbackTensor S T i z := by
  apply ContinuousMultilinearMap.ext
  intro v
  exact map_smul (originalNativeFrame S i z) _ _

theorem selfDualOutput_pullbackTensor (hS : S.GeometryConditions)
    (T : ASDAdjoint.CovariantTensor S.bundle 2) (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) :
    pullbackTensor S (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) i z =
      (nativeSelfDualProjection (originalNativeAtlas S) (OriginalNativeColour S)
        (KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS) i z.val
        (realAlternationLinear 4 2 ASDAdjoint.AdjointModel (pullbackTensor S T i z))).toContinuousMultilinearMap :=
  congrArg ContinuousAlternatingMap.toContinuousMultilinearMap (selfDualExterior_nativeFormAt S hS T i z)

theorem selfDualOutput_weighted_pullbackTensor (hS : S.GeometryConditions)
    (c : ASDGeometry.Complement S.completion → ℝ)
    (T : ASDAdjoint.CovariantTensor S.bundle 2) (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) :
    pullbackTensor S (fun q => c q • nativeTensorSelfDualOutput S.bundle S.metricData.metric T q) i z =
      c (originalNativePoint S i z) •
        (nativeSelfDualProjection (originalNativeAtlas S) (OriginalNativeColour S)
          (KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS) i z.val
          (realAlternationLinear 4 2 ASDAdjoint.AdjointModel (pullbackTensor S T i z))).toContinuousMultilinearMap := by
  rw [pullbackTensor_weighted, selfDualOutput_pullbackTensor S hS]

#print axioms exterior_nativeFormAt
#print axioms selfDualPart_nativeFormAt
#print axioms selfDualExterior_nativeFormAt
#print axioms selfDualExterior_weighted_nativeFormAt
#print axioms selfDualOutput_pullbackTensor
#print axioms selfDualOutput_weighted_pullbackTensor
end KnotHolonomy.P036OriginalPhysicalSelfDualOutput
