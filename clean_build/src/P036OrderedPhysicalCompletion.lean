import P036OriginalPhysicalFiniteCore
import P036CompletionExtension
import KnotHolonomy.ContractRevision20261021.FaithfulCompletion

/-! The same original ordered finite-jet completion embeds isometrically
in the literal original physical Sobolev module, in every tensor degree
and every Sobolev order. No atlas orientation law or onto premise is used. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036OrderedPhysicalCompletion
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalPhysicalFiniteCore
open KnotHolonomy.P036OriginalTargetSpace
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261021.DomainSubmodules
open NativeFiniteJets NativeSobolevCompletion
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p m : ℕ)
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) p)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
attribute [local instance] originalComplementMeasurableSpace originalComplementBorelSpace
local notation "G" => orderedForm S hS m p R
local notation "J" => physicalJetMapLinear S hS R m
local notation "Energy" => physicalJetMapLinear_norm_sq S hS R m
local notation "OldJets" => ContractRevision20261021.ASDDomains.JetSpace S.measure p m
local notation "OldCore" => ContractRevision20261021.ASDDomains.OrbifoldCore
  S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p m
local notation "oldMap" => ContractRevision20261021.ASDDomains.jetMap
  S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p m

include S hS p m R

def orderedJetCompletionMap : completedCore G →ₗᵢ[ℝ] OldJets :=
  KnotHolonomy.P036CompletionExtension.extension G J Energy

@[simp] theorem orderedJetCompletionMap_core (s : OriginalCore S p R) :
    orderedJetCompletionMap S hS p m R (coreInsertion G s) = J s :=
  KnotHolonomy.P036CompletionExtension.extension_core G J Energy s

theorem orderedJetCompletionMap_mem (u : completedCore G) :
    orderedJetCompletionMap S hS p m R u ∈
      revisedSobolevSubmodule
        S.bundle S.atlas S.adjoint S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p m := by
  let C : Set OldJets := closure (Set.range (oldMap : OldCore → OldJets))
  change orderedJetCompletionMap S hS p m R u ∈ C
  have hcore : Set.range (coreInsertion G) ⊆
      (orderedJetCompletionMap S hS p m R) ⁻¹' C := by
    rintro _ ⟨s,rfl⟩
    change orderedJetCompletionMap S hS p m R (coreInsertion G s) ∈ C
    rw [orderedJetCompletionMap_core]
    exact subset_closure (mem_range_self (physicalCore S hS R m s))
  exact closure_minimal hcore
    (isClosed_closure.preimage (orderedJetCompletionMap S hS p m R).continuous)
    (coreInsertion_denseRange G u)

/-- Literal old physical Sobolev module, with its inherited norm. -/
def orderedPhysicalCompletionMap :
    completedCore G →ₗᵢ[ℝ] OriginalTensorSobolevModule S p m where
  toFun u := ⟨orderedJetCompletionMap S hS p m R u, orderedJetCompletionMap_mem S hS p m R u⟩
  map_add' u v := Subtype.ext ((orderedJetCompletionMap S hS p m R).map_add u v)
  map_smul' c u := Subtype.ext ((orderedJetCompletionMap S hS p m R).map_smul c u)
  norm_map' u := (orderedJetCompletionMap S hS p m R).norm_map u

@[simp] theorem orderedPhysicalCompletionMap_core (s : OriginalCore S p R) :
    (orderedPhysicalCompletionMap S hS p m R (coreInsertion G s)).val = J s :=
  orderedJetCompletionMap_core S hS p m R s

theorem orderedPhysicalCompletionMap_norm (u : completedCore G) :
    ‖orderedPhysicalCompletionMap S hS p m R u‖ = ‖u‖ :=
  (orderedPhysicalCompletionMap S hS p m R).norm_map u

theorem orderedPhysicalCompletionMap_injective :
    Function.Injective (orderedPhysicalCompletionMap S hS p m R) :=
  (orderedPhysicalCompletionMap S hS p m R).injective

#print axioms orderedJetCompletionMap
#print axioms orderedJetCompletionMap_mem
#print axioms orderedPhysicalCompletionMap
#print axioms orderedPhysicalCompletionMap_core
end KnotHolonomy.P036OrderedPhysicalCompletion
