import PhysicalQuadrant
import PhysicalCapEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 12288

open Set Manifold MeasureTheory
open scoped Manifold

namespace Knot036.Added

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
  SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open KnotHolonomy.P043OriginalWeight
open Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037IncomingAuxiliary P037IncomingGeometry
open P043GlobalOrderedChannelEnergy P043ChannelMeasureTransport

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingMeasure P037OriginalFlat P039FlatSignedSource
open P043NativeTensorAlgebra NativeFiniteJets P043GlobalOrderedChannelEnergy
open P043GlobalCompactCapsSourceBound


universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩

local notation "rate" => effectiveRate (reducible := fun _ => True) (delta := S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)
local notation "ICap" => P043N01CapWeights.Incoming.channel x d n hn S hS hAb anchor w.B
  (rate false) (μ₀ false)
local notation "oldI" => P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor w.B D26
local notation "Inc" => P043GlobalCompactIncomingEnergy.inclusion x d n S
local notation "ch" => normalized809Family x d n S hn w.Q.D7.charts.beta
local notation "ICS" => P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le


theorem incoming_centre (q : incomingCapBall) (s : (Cap false).SourceCore) :
    ∃ z : E4, z ∈ (ch (.inr (.inl q))).domain ∧
      (ch (.inr (.inl q))).projection z = Inc (incomingNativeBallMap n q) ∧
      sourceEnergy (Cap false) 0 s ((Cap false).atlas.projection () z) =
        energy ICap 1 0 (oldI s) (capPoint x d q) := by
  letI := ICS
  have hDomain : q.val ∈ (ch (.inr (.inl q))).domain :=
    (Geometry.GG02.incoming863_chart_geometry q).2.2.1
  refine ⟨q.val, hDomain, ?_, ?_⟩
  · have hChart := Incoming809.incoming949_chart_exact q
    have hSource := Eq.mpr (congrArg (fun D : Set E4 => q.val ∈ D) hChart.1) q.property
    have hCentre : P030ExactHodge.incomingOriginalChart q q.val = q :=
      Subtype.ext (hChart.2.2 q.val hSource)
    k036_done congrArg (fun b : incomingCapBall => Inc (incomingNativeBallMap n b)) hCentre
  · have hRadial : radialHomeomorph x d (capPoint x d q) = q.val := by
      exact radialHomeomorph_cap ..
    have hPhysical : (Cap false).atlas.projection () q.val =
        physicalProjection x d n (capPoint x d q) :=
      (congrArg ((Cap false).atlas.projection ()) hRadial).symm.trans
        (P043IncomingPhysicalAtlas.projection_original x d n (capPoint x d q))
    have hEnergy := Knot036.Neck.incoming_physical_cap_energy x d n hn S hS hAb anchor w D26 s
      (capPoint x d q)
    k036_done (congrArg (sourceEnergy (Cap false) 0 s) hPhysical).trans hEnergy

#print axioms incoming_centre


end Knot036.Added
end
