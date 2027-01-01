import P029RelativeContractionCore
import P029HomogeneousProductLaws

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Set Function

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029RelativeCoordinates
open SC01 DR01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02ActualRelativeHorizontal DR02ActualProductNilpotence DR02ActualFiniteContraction
open DR02ActualAugmentationReceiver DR02ActualGradingAndDefect DR02ActualEmptyCellReceiver
attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "L" => P023DR04Labels.Label x d n hn raw
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ k, AddCommGroup (localForms x d n hn V k) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ k, Module ℂ (localForms x d n hn V k) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ k, AddCommGroup (localRelative x d n hn V k) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ k, Module ℂ (localRelative x d n hn V k) := fun _ => inferInstance

abbrev Cells (q : ℕ) (s : Finset L) : Type := localRelative x d n hn (W x d n hn raw s) q
abbrev Positive : Type := P029Homogeneous.Pos L (Cells x d n hn raw)
abbrev Total (N : ℕ) : Type := P029Homogeneous.Total L (Cells x d n hn raw) N

/-- The existing DR02 ker(b) is exactly the original positive cell product.
The equality of carriers is proved through the original empty-cell inverse. -/
def positiveEquiv : Pos x d n hn raw ≃ₗ[ℂ] Positive x d n hn raw where
  toFun a := ⟨a.val, P029RelativeGraded.pos_empty x d n hn raw a⟩
  invFun a := ⟨a.val, by
    change b x d n hn raw a.val = 0
    funext q
    change fromEmpty x d n hn raw q (a.val q ∅) = 0
    rw [a.property q,map_zero]⟩
  left_inv a := rfl
  right_inv a := rfl
  map_add' a b := rfl
  map_smul' c a := rfl

def totalEquiv (N : ℕ) :
    P029RelativeGraded.Total x d n hn raw N ≃ₗ[ℂ] Total x d n hn raw N where
  toFun a := ⟨positiveEquiv x d n hn raw a.val,a.property⟩
  invFun a := ⟨(positiveEquiv x d n hn raw).symm a.val,a.property⟩
  left_inv a := rfl
  right_inv a := rfl
  map_add' a b := rfl
  map_smul' c a := rfl

def differential (N : ℕ) : Total x d n hn raw N →ₗ[ℂ] Total x d n hn raw (N+1) :=
  (totalEquiv x d n hn raw (N+1)).toLinearMap.comp
    ((P029RelativeGraded.differential x d n hn raw N).comp
      (totalEquiv x d n hn raw N).symm.toLinearMap)

theorem differential_readback (N : ℕ) (a : Total x d n hn raw N) :
    (differential x d n hn raw N a).val.val = D x d n hn raw a.val.val := by
  exact ((actualDR02Data x d n hn raw).signedAugmentation.positive_chain
    ((positiveEquiv x d n hn raw).symm a.val)).symm

theorem differential_square (N : ℕ) :
    (differential x d n hn raw (N+1)).comp (differential x d n hn raw N) = 0 := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  apply Subtype.ext
  change (differential x d n hn raw (N+1) (differential x d n hn raw N a)).val.val = 0
  rw [differential_readback,differential_readback]
  have he := LinearMap.congr_fun
    (actualDR02Data x d n hn raw).signedAugmentation.total_square a.val.val
  simpa only [pow_two,Module.End.mul_apply,LinearMap.zero_apply] using he

def productD : Module.End ℂ (Positive x d n hn raw) :=
  P029Homogeneous.differentialFromGraded L (Cells x d n hn raw) (differential x d n hn raw)

theorem productD_square (a : Positive x d n hn raw) :
    productD x d n hn raw (productD x d n hn raw a) = 0 :=
  P029Homogeneous.differentialFromGraded_square L (Cells x d n hn raw)
    (differential x d n hn raw) (differential_square x d n hn raw) a

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029RelativeCoordinates
