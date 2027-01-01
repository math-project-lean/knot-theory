import P043RotationBetaTransport
import P043RotationFullOrderedSection

/-! Literal equality transport of full ordered SOURCE data. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationBetaTransport
open Geometry.GG02.NormalizedFamily809 P026FullFamilyGroupoid
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
universe u
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n} {β γ : ℝ}
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (h : β=γ) (D : Family x d n S hn β) {r : ℕ}

def ordered (s : P043RotationFullOrderedSection.Data D r) :
    P043RotationFullOrderedSection.Data (family h D) r := by
  cases h
  exact s

theorem ordered_read (s : P043RotationFullOrderedSection.Data D r)
    (i : Normalized809Index x d n S) (z : E4) :
    (ordered h D s).value i z=s.value i z := by cases h; rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationBetaTransport
