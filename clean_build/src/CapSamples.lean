import LeftCapTarget
import ClosedWeights
import RightCapDual
import CapsFromCylinder
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600
open Set Function Filter Topology Manifold
open scoped Manifold
open scoped ContDiff
namespace Knot036.SelectedOutput
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001


open Geometry.GG02 P037BandFields P037PairedSourceMetric P037Hodge P030ExactHodge
open ASDCharacteristicNumbers ASDNormalConventions P026OriginalContext
open P043RotationFullOrderedSection
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion


open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043RotationPhysicalCutoff P037PairedNative
local notation "Obs" => observation x d n S hS hAb anchor hn w pos hR
local notation "J" => Normalized809Index x d n S
local notation "ch" => normalized809Family x d n S hn w.Q.D7.charts.beta
local notation "g" => gC x d n S hn anchor w.B

open Geometry.GG02.Incoming809 Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809
open Geometry.GG26CanonicalFibre Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809 (incoming949Chart)
open SourceActualIncomingUnknotCollar001
open P037OriginalFlat P043RotationNativeLocalField P043NativeEnergyIntegration
variable [NeZero n] (D26 : GG26Data x d S hS hAb anchor)
  (di mi do₀ mo : ℝ)
local notation "Qi" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 di mi
local notation "Qo" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 do₀ mo
local notation "frame" => initialFrame S hS hAb anchor
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "old" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26
local notation "loc" => localField x d S hS hAb anchor (𝓡 4) C cv
variable (si : (P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 di mi).TargetCore)
  (so : (P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 do₀ mo).TargetCore)
local notation "O" => P043RotationCompactCapsTarget.core x d n S hS hAb anchor hn w pos hR D26 di mi do₀ mo si so
local notation "formN" => P043RotationCompactCapsTarget.full x d n S hS hAb anchor hn w pos hR D26 di mi do₀ mo si so
local notation "sm₀" => P043RotationCompactCapsTarget.scalar_smooth x d n S hS hAb anchor hn w pos hR D26 di mi do₀ mo si so
local notation "sm₂" => P043RotationCompactCapsTarget.two_smooth x d n S hS hAb anchor hn w pos hR D26 di mi do₀ mo si so
local notation "sd" => P043RotationCompactCapsTarget.two_selfDual x d n S hS hAb anchor hn w pos hR D26 di mi do₀ mo si so

def sampleI (z : E4) (v : Fin 2 → E4) : AdjointModel × AdjointModel :=
  ((frame).symm (si.1.val () z Fin.elim0), (frame).symm ((targetTwo (Qi) si.2).val () z v))

def sampleO (a : actual962FullPiece x d n) (z : E4) (v : Fin 2 → E4) :
    AdjointModel × AdjointModel := by
  letI := CS
  exact ((frame).symm ((loc) ((old) so.1) (param a) z Fin.elim0),
    (frame).symm ((loc) ((old) (targetTwo (Qo) so.2)) (param a) z v))

theorem caps_sampleI (a : incomingCapBall) (z : E4)
    (hz : z ∈ (incoming949Chart x d n S hn a).domain) (v : Fin 2 → E4) :
    (Obs) (O) (.inr (.inl a)) z v = g ((incoming949Chart x d n S hn a).projection z) •
      sampleI x d n S hS hAb anchor hn w D26 di mi si z v := by
  have h := observation_of_core x d n S hS hAb anchor hn w pos hR
    (formN) (sm₀) (sm₂) (sd) (.inr (.inl a)) z hz v
  have h₀ := P043RotationCompactCapsTarget.full_scalar_incoming x d n S hS hAb anchor hn w pos hR D26 di mi do₀ mo si so a z hz
  have h₂ := P043RotationCompactCapsTarget.full_two_incoming x d n S hS hAb anchor hn w pos hR D26 di mi do₀ mo si so a z hz
  refine h.trans ?_
  apply Prod.ext
  · k036_done congrArg (fun q : NativeOrdered 4 0 AdjointModel => q Fin.elim0) h₀
  · k036_done congrArg (fun q : NativeOrdered 4 2 AdjointModel => q v) h₂

theorem caps_sampleO (a : actual962FullPiece x d n) (z : E4)
    (hz : z ∈ (outgoing809NormalizedChart x d n S hn a).domain) (v : Fin 2 → E4) :
    (Obs) (O) (.inl a) z v = g ((outgoing809NormalizedChart x d n S hn a).projection z) •
      sampleO x d n S hS hAb anchor hn w D26 do₀ mo so a z v := by
  letI := CS
  have h := observation_of_core x d n S hS hAb anchor hn w pos hR
    (formN) (sm₀) (sm₂) (sd) (.inl a) z hz v
  have h₀ := P043RotationCompactCapsTarget.full_scalar_outgoing x d n S hS hAb anchor hn w pos hR D26 di mi do₀ mo si so a z hz
  have h₂ := P043RotationCompactCapsTarget.full_two_outgoing x d n S hS hAb anchor hn w pos hR D26 di mi do₀ mo si so a z hz
  refine h.trans ?_
  apply Prod.ext
  · k036_done congrArg (fun q : NativeOrdered 4 0 AdjointModel => q Fin.elim0) h₀
  · k036_done congrArg (fun q : NativeOrdered 4 2 AdjointModel => q v) h₂

theorem caps_off (i : J) (z : E4) (hz : z ∈ (ch i).domain)
    (hg : g ((ch i).projection z) = 0) (v : Fin 2 → E4) :
    (Obs) (O) i z v = 0 := by
  have h := observation_of_core x d n S hS hAb anchor hn w pos hR
    (formN) (sm₀) (sm₂) (sd) i z hz v
  have h₀ := P043RotationCompactCapsTarget.full_scalar_zero x d n S hS hAb anchor hn w pos hR D26 di mi do₀ mo si so i z hg
  have h₂ := P043RotationCompactCapsTarget.full_two_zero x d n S hS hAb anchor hn w pos hR D26 di mi do₀ mo si so i z hg
  refine h.trans ?_
  apply Prod.ext
  · k036_done congrArg (fun q : NativeOrdered 4 0 AdjointModel => q Fin.elim0) h₀
  · k036_done congrArg (fun q : NativeOrdered 4 2 AdjointModel => q v) h₂

#print axioms sampleI
#print axioms sampleO
#print axioms caps_sampleI
#print axioms caps_sampleO
#print axioms caps_off
end Knot036.SelectedOutput
end
