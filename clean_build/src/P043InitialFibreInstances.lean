import P037OriginalSignedFlat

/-! Explicit names for the unchanged original initial-fibre instances.
These are definitional aliases, used to keep concrete cap elaboration small. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043InitialFibreInstances
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG26CanonicalFibre P037OriginalFlat
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ} [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
local notation "V" => InitialFibre x d S hS hAb anchor
abbrev normed : NormedAddCommGroup V := inferInstance
abbrev inner : InnerProductSpace ℝ V := inferInstance
abbrev frame : AdjointModel ≃ₗᵢ[ℝ] V := initialFrame S hS hAb anchor
#print axioms normed
#print axioms inner
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043InitialFibreInstances
end
