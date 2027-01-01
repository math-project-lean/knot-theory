import P043RotationSelectedCore

/-! Extensional linearity through the literal selected coordinates.
The helper works before a concrete original Paired witness is inserted. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedCore
open Geometry.GG02.NormalizedFamily809 GG28Construction
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (D28 : GG28Data x d n S hS hAb anchor hn D7)
  (D29 : GG29Data x d n S hS hAb anchor hn D7 D28)

theorem eq_add_of_read (s t u : Core x d n S hS hAb anchor hn D7 D28 D29)
    (h : ∀i z,z∈D7.native.domain i→∀v : Fin 1→E4,
      selectedCoordinates x d n S hS hAb anchor hn D7 i (u.val i z v)=
      selectedCoordinates x d n S hS hAb anchor hn D7 i (s.val i z v)+
      selectedCoordinates x d n S hS hAb anchor hn D7 i (t.val i z v)) : u=s+t := by
  apply NativeCompactCore.ext_on
  intro i z hz
  apply ContinuousMultilinearMap.ext
  intro v
  apply (selectedCoordinates x d n S hS hAb anchor hn D7 i).injective
  change selectedCoordinates x d n S hS hAb anchor hn D7 i (u.val i z v)=
    selectedCoordinates x d n S hS hAb anchor hn D7 i (s.val i z v+t.val i z v)
  rw [map_add]
  exact h i z hz v

theorem eq_smul_of_read (c : ℝ) (s u : Core x d n S hS hAb anchor hn D7 D28 D29)
    (h : ∀i z,z∈D7.native.domain i→∀v : Fin 1→E4,
      selectedCoordinates x d n S hS hAb anchor hn D7 i (u.val i z v)=
      c•selectedCoordinates x d n S hS hAb anchor hn D7 i (s.val i z v)) : u=c•s := by
  apply NativeCompactCore.ext_on
  intro i z hz
  apply ContinuousMultilinearMap.ext
  intro v
  apply (selectedCoordinates x d n S hS hAb anchor hn D7 i).injective
  change selectedCoordinates x d n S hS hAb anchor hn D7 i (u.val i z v)=
    selectedCoordinates x d n S hS hAb anchor hn D7 i (c•s.val i z v)
  rw [map_smul]
  exact h i z hz v

#print axioms eq_add_of_read
#print axioms eq_smul_of_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedCore
