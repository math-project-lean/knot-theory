import P037ClosedSourceArrowRetarget

/-! Equality of the actual target index preserves its projection at the
same literal arrow point. This is pure index transport with no new
geometric premise and is used before substituting the canonical SOURCE lift. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ClosedSourceArrowRetarget
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG01 Geometry.GG02 Geometry.GG02.Incoming809
open Geometry.GG41Original Geometry.GG41Product
open P037BandPoints P037FullOriginalCapCenters
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingBallNative001

open Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809 Geometry.GG06.Rescue809
open Geometry.GG02.Reentry983
open P026FullBundle P026FullFamilyGroupoid P037OriginalSourceSections
universe u
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n} {β : ℝ}
local instance : TopologicalSpace
    (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable {i j k : Normalized809Index x d n S}

theorem retarget_projection (A : Arrow x d n S hn β i j) (h : j=k) (y : E4) :
    (normalized809Family x d n S hn β k).projection ((retarget A h).base y) =
      (normalized809Family x d n S hn β j).projection (A.base y) := by
  cases h
  rfl

#print axioms retarget_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ClosedSourceArrowRetarget
