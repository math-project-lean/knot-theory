import P036OriginalTargetDensityCutoffConvergence
import P036ExactOriginalCutoff

/-! Retained original source input for the N11 receiver. This uses the
same proved compact-tail construction at rank one and the same original
source closure. It does not supply or replace the other N11 channels. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.P002I02
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalPhysicalFiniteCore
open KnotHolonomy.ContractRevision20261109.SourceNativeCutoffCompletion
open KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

/-- Every original finite-order ordered Sobolev carrier receives the literal
physical native compact core jet tuple. The metric, reference and measure
are the original ones for every p and m. -/
def originalOrderedCoreMap (p m : ℕ)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) p) :
    OriginalCore S p R →ₗ[ℝ] OriginalTensorSobolevModule S p m where
  toFun s := ⟨physicalJetMapLinear S hS R m s, by
    change cutoffJetMap S p m (physicalCore S hS R m s) ∈
      closure (range (cutoffJetMap S p m))
    exact subset_closure (mem_range_self (physicalCore S hS R m s))⟩
  map_add' s t := Subtype.ext ((physicalJetMapLinear S hS R m).map_add s t)
  map_smul' c s := Subtype.ext ((physicalJetMapLinear S hS R m).map_smul c s)

@[simp] theorem originalOrderedCoreMap_value (p m : ℕ)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) p) (s : OriginalCore S p R) :
    (originalOrderedCoreMap S hS p m R s).val =
      cutoffJetMap S p m (physicalCore S hS R m s) := rfl

def originalOldOrderedCore (p m : ℕ) (a : originalFiniteCore S p m) :
    OriginalTensorSobolevModule S p m :=
  ⟨cutoffJetMap S p m a,subset_closure (mem_range_self a)⟩

theorem originalOldOrderedCore_mem_nativeClosure (p m : ℕ)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) p) (a : originalFiniteCore S p m) :
    originalOldOrderedCore S p m a ∈ closure (range (originalOrderedCoreMap S hS p m R)) := by
  let seq : ℕ → OriginalCore S p R := fun n =>
    originalTensorCutoffCore S hS (2+(n:ℝ)) (le_add_of_nonneg_right (Nat.cast_nonneg n))
      a.val.val a.val.property.1 a.property R
  have hlim : Tendsto (fun n => originalOrderedCoreMap S hS p m R (seq n)) atTop
      (𝓝 (originalOldOrderedCore S p m a)) := by
    apply tendsto_subtype_rng.mpr
    exact originalCutoffSequence_jetMap_tendsto S hS p m R a
  apply isClosed_closure.mem_of_tendsto hlim
  exact Eventually.of_forall (fun n => subset_closure (mem_range_self (seq n)))

/-- Actual compact-native core density for all original finite tensor
ranks and Sobolev orders, derived by the same proved tail approximation. -/
theorem originalOrderedCoreMap_denseRange (p m : ℕ)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) p) : DenseRange (originalOrderedCoreMap S hS p m R) := by
  intro y
  obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.mp
    (show y.val ∈ closure (range (cutoffJetMap S p m)) from y.property)
  choose a ha using hv
  have hlim' : Tendsto (fun n => originalOldOrderedCore S p m (a n)) atTop (𝓝 y) := by
    apply tendsto_subtype_rng.mpr
    convert hlim using 1
    funext n
    exact ha n
  apply isClosed_closure.mem_of_tendsto hlim'
  exact Eventually.of_forall (fun n => originalOldOrderedCore_mem_nativeClosure S hS p m R (a n))

/-- Exact retained A source core map, with the original unrenormalized jet tuple. -/
def retainedSourceCoreMap : OriginalCore S 1 R1 →ₗ[ℝ] actualGraphSource S where
  toFun s := ⟨physicalJetMapLinear S hS R1 S.order s, by
    change cutoffJetMap S 1 S.order (physicalCore S hS R1 S.order s) ∈
      closure (range (cutoffJetMap S 1 S.order))
    exact subset_closure (mem_range_self (physicalCore S hS R1 S.order s))⟩
  map_add' s t := Subtype.ext ((physicalJetMapLinear S hS R1 S.order).map_add s t)
  map_smul' c s := Subtype.ext ((physicalJetMapLinear S hS R1 S.order).map_smul c s)

@[simp] theorem retainedSourceCoreMap_value (s : OriginalCore S 1 R1) :
    (retainedSourceCoreMap S hS R1 s).val =
      cutoffJetMap S 1 S.order (physicalCore S hS R1 S.order s) := rfl

def retainedOldSourceCore (a : originalFiniteCore S 1 S.order) : actualGraphSource S :=
  ⟨cutoffJetMap S 1 S.order a,subset_closure (mem_range_self a)⟩

theorem retainedOldSourceCore_mem_nativeClosure (a : originalFiniteCore S 1 S.order) :
    retainedOldSourceCore S a ∈ closure (range (retainedSourceCoreMap S hS R1)) := by
  let seq : ℕ → OriginalCore S 1 R1 := fun n =>
    originalTensorCutoffCore S hS (2+(n:ℝ)) (le_add_of_nonneg_right (Nat.cast_nonneg n))
      a.val.val a.val.property.1 a.property R1
  have hlim : Tendsto (fun n => retainedSourceCoreMap S hS R1 (seq n)) atTop
      (𝓝 (retainedOldSourceCore S a)) := by
    apply tendsto_subtype_rng.mpr
    exact originalCutoffSequence_jetMap_tendsto S hS 1 S.order R1 a
  apply isClosed_closure.mem_of_tendsto hlim
  exact Eventually.of_forall (fun n => subset_closure (mem_range_self (seq n)))

/-- Actual retained source density derived from the same cutoff construction. -/
theorem retainedSourceCoreMap_denseRange : DenseRange (retainedSourceCoreMap S hS R1) := by
  intro y
  obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.mp
    (show y.val ∈ closure (range (cutoffJetMap S 1 S.order)) from y.property)
  choose a ha using hv
  have hlim' : Tendsto (fun n => retainedOldSourceCore S (a n)) atTop (𝓝 y) := by
    apply tendsto_subtype_rng.mpr
    convert hlim using 1
    funext n
    exact ha n
  apply isClosed_closure.mem_of_tendsto hlim'
  exact Eventually.of_forall (fun n => retainedOldSourceCore_mem_nativeClosure S hS R1 (a n))

#print axioms originalOrderedCoreMap
#print axioms originalOrderedCoreMap_denseRange
#print axioms retainedSourceCoreMap
#print axioms retainedSourceCoreMap_denseRange
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
