import P029RelativeCoordinates
import P029RelativeContraction
import P029EquivComparison

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16384

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029RelativeCoordinates
open SC01 DR01 P029FiniteFiltration
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02ActualAugmentationReceiver
attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "L" => P023DR04Labels.Label x d n hn raw
local instance : ∀q,AddCommGroup (Erel x d n hn q) := relativeGroups x d n hn
local instance : ∀q,Module ℂ (Erel x d n hn q) := relativeMods x d n hn
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, AddCommGroup (localForms x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, Module ℂ (localForms x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, AddCommGroup (localRelative x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, Module ℂ (localRelative x d n hn V q) := fun _ => inferInstance
local instance : ∀q,AddCommGroup (Total x d n hn raw q) := fun _ => inferInstance
local instance : ∀q,Module ℂ (Total x d n hn raw q) := fun _ => inferInstance
local instance : ∀q,AddCommGroup (P029RelativeGraded.Total x d n hn raw q) := fun q =>
  (P029RelativeGraded.purePos x d n hn raw q).addCommGroup
local instance : ∀q,Module ℂ (P029RelativeGraded.Total x d n hn raw q) := fun q =>
  (P029RelativeGraded.purePos x d n hn raw q).module

def inclusion (N : ℕ) : Erel x d n hn N →ₗ[ℂ] Total x d n hn raw N :=
  (totalEquiv x d n hn raw N).toLinearMap.comp
    (P029RelativeGraded.inclusion x d n hn raw N)

theorem totalEquiv_chain (N : ℕ) (a : P029RelativeGraded.Total x d n hn raw N) :
    differential x d n hn raw N (totalEquiv x d n hn raw N a) =
      totalEquiv x d n hn raw (N+1) (P029RelativeGraded.differential x d n hn raw N a) := by
  exact congrArg (fun b : P029RelativeGraded.Total x d n hn raw N =>
    totalEquiv x d n hn raw (N+1) (P029RelativeGraded.differential x d n hn raw N b))
    ((totalEquiv x d n hn raw N).symm_apply_apply a)

theorem inclusion_chain (N : ℕ) (a : Erel x d n hn N) :
    differential x d n hn raw N (inclusion x d n hn raw N a) =
      inclusion x d n hn raw (N+1) (dRel x d n hn N a) := by
  change differential x d n hn raw N
    (totalEquiv x d n hn raw N (P029RelativeGraded.inclusion x d n hn raw N a)) = _
  rw [totalEquiv_chain,P029RelativeGraded.inclusion_chain]
  rfl

theorem augmentation_comparison : ComparisonWitness
    (fun q => Erel x d n hn q) (fun q => Total x d n hn raw q)
    (fun q => (dRel x d n hn q).toAddMonoidHom)
    (fun q => (differential x d n hn raw q).toAddMonoidHom)
    (fun q => (inclusion x d n hn raw q).toAddMonoidHom) := by
  apply comparison_comp
    (fun q => Erel x d n hn q) (fun q => ↥(P029RelativeGraded.Total x d n hn raw q))
    (fun q => Total x d n hn raw q)
    (fun q => (dRel x d n hn q).toAddMonoidHom)
    (fun q => (P029RelativeGraded.differential x d n hn raw q).toAddMonoidHom)
    (fun q => (differential x d n hn raw q).toAddMonoidHom)
    (fun q => (P029RelativeGraded.inclusion x d n hn raw q).toAddMonoidHom)
    (fun q => (totalEquiv x d n hn raw q).toLinearMap.toAddMonoidHom)
    (P029RelativeGraded.inclusion_chain x d n hn raw)
    (totalEquiv_chain x d n hn raw)
    (P029RelativeGraded.augmentation_comparison x d n hn raw)
  exact comparison_of_equiv
    (fun q => ↥(P029RelativeGraded.Total x d n hn raw q)) (fun q => Total x d n hn raw q)
    (fun q => (P029RelativeGraded.differential x d n hn raw q).toAddMonoidHom)
    (fun q => (differential x d n hn raw q).toAddMonoidHom)
    (fun q => (totalEquiv x d n hn raw q).toAddEquiv)
    (totalEquiv_chain x d n hn raw)

theorem inclusion_singleton (N : ℕ) (a : Erel x d n hn N) (l : L) :
    (inclusion x d n hn raw N a).val.val N {l} =
      restrictRelative x d n hn (W x d n hn raw {l}) N a := by
  change (i x d n hn raw (P029RelativeGraded.singleGlobal x d n hn N a)).val N {l} = _
  rw [(actualDR02Data x d n hn raw).signedAugmentation.singleton,
    P029RelativeGraded.singleGlobal_same]

theorem inclusion_card_ne (N : ℕ) (a : Erel x d n hn N) (q : ℕ) (s : Finset L)
    (hs : s.card ≠ 1) : (inclusion x d n hn raw N a).val.val q s = 0 :=
  (actualDR02Data x d n hn raw).signedAugmentation.zero_elsewhere _ q s hs

theorem inclusion_degree_ne (N q : ℕ) (hq : q≠N) (a : Erel x d n hn N) (s : Finset L) :
    (inclusion x d n hn raw N a).val.val q s = 0 := by
  by_cases hs : s.card=1
  · exact (inclusion x d n hn raw N a).property q s (by rw [hs]; omega)
  · exact inclusion_card_ne x d n hn raw N a q s hs

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029RelativeCoordinates
