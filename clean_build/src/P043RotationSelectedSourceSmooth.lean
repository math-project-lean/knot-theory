import P043RotationSelectedSource
import P043RotationCanonicalSmooth

/-! The full SOURCE produced by the genuine selected compact core is
smooth on every actual normalized chart, not only selected charts. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedSource
open Geometry.GG02.NormalizedFamily809 GG28Construction
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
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
  (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn D7 D28 D29)

theorem full_one_smooth (g : CapFilledCarrier x d n→E4→L[ℝ]E4→L[ℝ]ℝ)
    (D5 : GG05Data x d n S hn g D7.charts.beta)
    (i : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ ((fullSection x d n S hS hAb anchor hn D7 D28 D29 s).one i)
      (normalized809Family x d n S hn D7.charts.beta i).domain :=
  (P043RotationCanonicalSection.canonicalOne_smooth
    (sourceSection x d n S hS hAb anchor hn D7 D28 D29 s)
    (one_smooth x d n S hS hAb anchor hn D7 D28 D29 s) i).mono
      (fun z hz=>sourceDomain_all x d n S hn D7 g D5 i z hz)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedSource
