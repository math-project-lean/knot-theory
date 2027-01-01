import P043RotationSelectedCore

/-! Literal readback of the existing selected core, proved at generic
D7/D28/D29 before any large original witness is substituted. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedCore
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid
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
  (s : Normalized809Index x d n S→E4→E4→L[ℝ]AdjointModel)
  (hsm : ∀i,ContDiffOn ℝ ∞ (s i)
    (normalized809Family x d n S hn D7.charts.beta i).domain)
  (hcov : ∀ {i j} (A : Arrow x d n S hn D7.charts.beta i j) z,
    z∈A.base.source→∀v,s j (A.base z) (fderiv ℝ A.base z v)=D29.ordinary.family.E A z (s i z v))
  (K : Set (ActualTwoCapAttachment x d S.completion)) (hK : IsCompact K)
  (hsup : ∀i z,z∈(normalized809Family x d n S hn D7.charts.beta i).domain→
    (normalized809Family x d n S hn D7.charts.beta i).projection z∉K→s i z=0)

theorem core_read (i : D7.native.Chart) (z : E4) (hz : z∈D7.native.domain i) (v : Fin 1→E4) :
    selectedCoordinates x d n S hS hAb anchor hn D7 i
      ((core x d n S hS hAb anchor hn D7 D28 D29 s hsm hcov K hK hsup).val i z v)=
      s (D7.charts.finite.index i) z (v 0) :=
  family_read x d n S hS hAb anchor hn D7 s i z hz v

#print axioms core_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedCore
