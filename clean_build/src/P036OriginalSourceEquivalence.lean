import P036OrderedPhysicalCompletion
import P036OriginalTargetDensitySourceReceiver

/-! The unchanged original source completion and its actual physical
isometry. Onto follows from the proved actual compact-core density. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology
namespace KnotHolonomy.P036OriginalSourceEquivalence
private theorem onto_of_dense_core {E F T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : E →ₗᵢ[ℝ] F) (ins : T → E) (f : T → F)
    (hcore : ∀ t, C (ins t) = f t) (hd : DenseRange f) :
    Function.Surjective C := by
  have hs : Set.range f ⊆ Set.range C := by
    rintro _ ⟨t,rfl⟩
    exact ⟨ins t,hcore t⟩
  intro y
  exact closure_minimal hs C.isometry.isClosedEmbedding.isClosed_range (hd y)

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalTargetSpace
open KnotHolonomy.P036OrderedPhysicalCompletion
open KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
open NativeFiniteJets NativeSobolevCompletion P036OriginalTargetDensity
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
local notation "G" => orderedForm S hS S.order 1 R1
abbrev E_an := completedCore G
def C_E : E_an S hS R1 →ₗᵢ[ℝ] actualGraphSource S :=
  orderedPhysicalCompletionMap S hS 1 S.order R1

theorem C_E_core (s : OriginalCore S 1 R1) :
    C_E S hS R1 (coreInsertion G s) = retainedSourceCoreMap S hS R1 s :=
  Subtype.ext (orderedPhysicalCompletionMap_core S hS 1 S.order R1 s)

theorem C_E_surjective : Function.Surjective (C_E S hS R1) :=
  onto_of_dense_core (C_E S hS R1) (coreInsertion G) (retainedSourceCoreMap S hS R1)
    (C_E_core S hS R1) (retainedSourceCoreMap_denseRange S hS R1)

def sourceEquivalence : E_an S hS R1 ≃ₗᵢ[ℝ] actualGraphSource S :=
  LinearIsometryEquiv.ofSurjective (C_E S hS R1) (C_E_surjective S hS R1)
def J_E : actualGraphSource S ≃ₗᵢ[ℝ] E_an S hS R1 := (sourceEquivalence S hS R1).symm

theorem J_E_C_E (x : E_an S hS R1) : J_E S hS R1 (C_E S hS R1 x) = x :=
  (sourceEquivalence S hS R1).symm_apply_apply x
theorem C_E_J_E (y : actualGraphSource S) : C_E S hS R1 (J_E S hS R1 y) = y :=
  (sourceEquivalence S hS R1).apply_symm_apply y
theorem J_E_symm (x : E_an S hS R1) : (J_E S hS R1).symm x = C_E S hS R1 x := rfl

#print axioms C_E
#print axioms C_E_core
#print axioms C_E_surjective
#print axioms J_E
#print axioms J_E_C_E
#print axioms C_E_J_E
end KnotHolonomy.P036OriginalSourceEquivalence
