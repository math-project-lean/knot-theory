import P029RelativeContractionCore
import P029ContractionComparison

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
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029RelativeGraded
open SC01 DR01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02ActualRelativeHorizontal DR02ActualProductNilpotence DR02ActualFiniteContraction
open DR02ActualAugmentationReceiver DR02ActualGradingAndDefect DR02ActualEmptyCellReceiver
attribute [local irreducible] rawSelected

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "L" => P023DR04Labels.Label x d n hn raw
local notation "AllR" => All x d n hn raw
local notation "PosR" => Pos x d n hn raw
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ k, AddCommGroup (localForms x d n hn V k) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ k, Module ℂ (localForms x d n hn V k) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ k, AddCommGroup (localRelative x d n hn V k) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ k, Module ℂ (localRelative x d n hn V k) := fun _ => inferInstance

theorem homotopy_zero (a : Total x d n hn raw 0) :
    inclusion x d n hn raw 0 (retraction x d n hn raw 0 a) +
      homotopy x d n hn raw 0 (differential x d n hn raw 0 a) = a := by
  apply Subtype.ext
  have he := (actualDR02Data x d n hn raw).signedAugmentation.positive_homotopy a.val
  have hd : DT x d n hn raw (h x d n hn raw a.val) = 0 :=
    (congrArg (DT x d n hn raw) (h_zero_grade x d n hn raw a)).trans
      (map_zero (DT x d n hn raw))
  have hp := congrArg (i x d n hn raw) (P_single x d n hn raw 0 a)
  have hz := P029FiniteFiltration.remove_zero_middle hd he
  exact (congrArg (fun z => z + h x d n hn raw (DT x d n hn raw a.val)) hp.symm).trans hz

local instance : AddCommGroup PosR := (Pos x d n hn raw).addCommGroup
local instance : Module ℂ PosR := (Pos x d n hn raw).module
local instance : ∀ q, AddCommGroup (Total x d n hn raw q) := fun q => (purePos x d n hn raw q).addCommGroup
local instance : ∀ q, Module ℂ (Total x d n hn raw q) := fun q => (purePos x d n hn raw q).module


/-- Original global relative forms and the actual positive signed Čech
total have the same cohomology, with displayed inverse representatives. -/
theorem augmentation_comparison : P029FiniteFiltration.ComparisonWitness
    (fun q => Erel x d n hn q) (fun q => Total x d n hn raw q)
    (fun q => (dRel x d n hn q).toAddMonoidHom)
    (fun q => (differential x d n hn raw q).toAddMonoidHom)
    (fun q => (inclusion x d n hn raw q).toAddMonoidHom) :=
  P029FiniteFiltration.comparison_of_contraction
    (fun q => ↥(Erel x d n hn q)) (fun q => ↥(Total x d n hn raw q))
    (fun q => (dRel x d n hn q).toAddMonoidHom)
    (fun q => (differential x d n hn raw q).toAddMonoidHom)
    (fun q => (inclusion x d n hn raw q).toAddMonoidHom)
    (fun q => (retraction x d n hn raw q).toAddMonoidHom)
    (fun q => (homotopy x d n hn raw q).toAddMonoidHom)
    (retraction_chain x d n hn raw)
    (retraction_inclusion x d n hn raw)
    (homotopy_zero x d n hn raw)
    (homotopy_succ x d n hn raw)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029RelativeGraded
