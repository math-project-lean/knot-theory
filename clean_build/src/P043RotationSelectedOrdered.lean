import P043RotationSelectedTensorCore
import P043RotationFullOrderedSection

/-! Every ordered rank of an actual full normalized section, read in the
same selected D7/D28/D29 fibres with every true derivative slot. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedOrdered
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections P043RotationFullOrderedSection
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
local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn D7

abbrev Core (r : ℕ) := P043RotationSelectedTensorCore.Core
  x d n S hS hAb anchor hn D7 D28 D29 r

variable {r : ℕ} (s : Data D29.ordinary.family r)

def core
    (K : Set (ActualTwoCapAttachment x d S.completion)) (hK : IsCompact K)
    (hsup : ∀i z,z∈(normalized809Family x d n S hn D7.charts.beta i).domain→
      (normalized809Family x d n S hn D7.charts.beta i).projection z∉K→s.value i z=0) :
    Core x d n S hS hAb anchor hn D7 D28 D29 r :=
  P043RotationSelectedTensorCore.core x d n S hS hAb anchor hn D7 D28 D29 r
    s.value s.smooth (fun A z hz v=>s.covariant A z hz v) K hK hsup

theorem core_read
    (K : Set (ActualTwoCapAttachment x d S.completion)) (hK : IsCompact K)
    (hsup : ∀i z,z∈(normalized809Family x d n S hn D7.charts.beta i).domain→
      (normalized809Family x d n S hn D7.charts.beta i).projection z∉K→s.value i z=0)
    (i : D7.native.Chart) (z : E4) (hz : z∈D7.native.domain i) (v : Fin r→E4) :
    e i ((core x d n S hS hAb anchor hn D7 D28 D29 s K hK hsup).val i z v)=
      s.value (D7.charts.finite.index i) z v :=
  P043RotationSelectedTensorCore.family_read x d n S hS hAb anchor hn D7 r s.value i z hz v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedOrdered
