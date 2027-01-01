import RightCapTarget
import CapSamples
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
local notation "frame" => initialFrame S hS hAb anchor
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "loc" => localField x d S hS hAb anchor (𝓡 4) C cv

open P043RotationNativeCoordinates
variable (s : P043RotationSelectedTarget.TargetCore x d n S hS hAb anchor hn w pos hR)
local notation "L" => leftTarget x d n S hS hAb anchor hn w pos hR s D26 di
local notation "R" => rightTarget x d n S hS hAb anchor hn w pos hR s D26 do₀
local notation "t₀" => scalarData x d n S hS hAb anchor hn w pos hR s
local notation "t₂" => twoData x d n S hS hAb anchor hn w pos hR s
local notation "nView" => P043RotationCompactCapsTarget.core x d n S hS hAb anchor hn w pos hR D26
  di (-di) do₀ (-do₀)
local notation "idxN" => P043RotationCapSources.index x d n S

private theorem undo {U V₁ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    (F₀ : U ≃ₗᵢ[ℝ] V₁) {a b : V₁} {p : U} {r : ℝ}
    (ha : a = b) (hb : b = r • F₀ p) : F₀.symm a = r • p := by
  rw [ha,hb,map_smul,LinearIsometryEquiv.symm_apply_apply]

theorem left_sample (a : incomingCapBall) (z : E4)
    (hz : z ∈ (incoming949Chart x d n S hn a).domain) (v : Fin 2 → E4) :
    sampleI x d n S hS hAb anchor hn w D26 di (-di) (L) z v =
      g ((incoming949Chart x d n S hn a).projection z) • (Obs) s (.inr (.inl a)) z v := by
  have he := leftTarget_read x d n S hS hAb anchor hn w pos hR s D26 di
  have h0 := congrArg (fun t : P043RotationIncomingEnergy.QuotientCore x d n S hS hAb anchor D26 0 =>
      t.val () z Fin.elim0) he.1
  have h2 := congrArg (fun t : P043RotationIncomingEnergy.QuotientCore x d n S hS hAb anchor D26 2 =>
      t.val () z v) he.2
  have h₀ := left_read x d n S hS hAb anchor hn w pos hR D26 (t₀) leftCenter a z hz Fin.elim0
  have h₂ := left_read x d n S hS hAb anchor hn w pos hR D26 (t₂) leftCenter a z hz v
  apply Prod.ext
  · k036_done undo (frame) h0 h₀
  · k036_done undo (frame) h2 h₂

theorem right_sample (a : actual962FullPiece x d n) (z : E4)
    (hz : z ∈ (outgoing809NormalizedChart x d n S hn a).domain) (v : Fin 2 → E4) :
    sampleO x d n S hS hAb anchor hn w D26 do₀ (-do₀) (R) a z v =
      g ((outgoing809NormalizedChart x d n S hn a).projection z) • (Obs) s (.inl a) z v := by
  letI := CS
  have he := rightTarget_read x d n S hS hAb anchor hn w pos hR s D26 do₀
  have h0 := congrArg (fun t : OrderedCore x d S hS hAb anchor (𝓡 4) C cv 0 =>
      (loc) t (param a) z Fin.elim0) he.1
  have h2 := congrArg (fun t : OrderedCore x d S hS hAb anchor (𝓡 4) C cv 2 =>
      (loc) t (param a) z v) he.2
  have h₀ := capOld_read x d n S hS hAb anchor hn w pos hR (t₀) a z hz Fin.elim0
  have h₂ := capOld_read x d n S hS hAb anchor hn w pos hR (t₂) a z hz v
  apply Prod.ext
  · k036_done undo (frame) h0 h₀
  · k036_done undo (frame) h2 h₂

theorem caps_square (i : J) (z : E4) (hz : z ∈ (ch i).domain) (v : Fin 2 → E4) :
    (Obs) ((nView) (L) (R)) i z v =
      g ((ch i).projection z) • g ((ch i).projection z) • (Obs) s i z v := by
  refine extend_square x d n S hS hAb anchor hn w pos hR ((nView) (L) (R)) s (idxN) g
    (P043RotationCompactCaps.support_source x d n S anchor hn w)
    (caps_off x d n S hS hAb anchor hn w pos hR D26 di (-di) do₀ (-do₀) (L) (R)) ?_ i z hz v
  intro j y h u
  cases j with
  | inl a =>
    have h₁ := caps_sampleO x d n S hS hAb anchor hn w pos hR D26 di (-di) do₀ (-do₀) (L) (R) a y h u
    have h₂ := right_sample x d n S hS hAb anchor hn w pos hR D26 do₀ s a y h u
    k036_done h₁.trans (congrArg (fun q : AdjointModel × AdjointModel =>
      g ((outgoing809NormalizedChart x d n S hn a).projection y) • q) h₂)
  | inr a =>
    have h₁ := caps_sampleI x d n S hS hAb anchor hn w pos hR D26 di (-di) do₀ (-do₀) (L) (R) a y h u
    have h₂ := left_sample x d n S hS hAb anchor hn w pos hR D26 di s a y h u
    k036_done h₁.trans (congrArg (fun q : AdjointModel × AdjointModel =>
      g ((incoming949Chart x d n S hn a).projection y) • q) h₂)

#print axioms left_sample
#print axioms right_sample
#print axioms caps_square
end Knot036.SelectedOutput
end
