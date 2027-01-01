import K036OutgoingMixed
import NormalCover036
import RightCapRead
import PhysicalEnergyLaw
import PostedDerivative
import SelectedFull
import IncomingCentre
import CapSupport
import LeftCapRead
import PostedReturn
import EndHodgeRead
import ClosedSourceValues
import SubtypeRoots036
import InversePath036
import FlatClosedSourceValues036
import TestRegion036
import Unweight
import PullOne
import VerticalPart036
import ColourWrapper036
import ColourIndex036
noncomputable section
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
namespace Knot036.Recolour
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open KnotHolonomy.P043OriginalWeight
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure
open ActualReferencePairClosure ActualReferencePairFredholm
open Geometry.GG26CanonicalFibre
open P037SameWitness Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037IncomingAuxiliary P037IncomingGeometry
open Knot036.Neck
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261030.ActualRegularUniformPhysicalTailEnergy (actualGeometryConditions_withWeight)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open P036OriginalTargetDensity
set_option Elab.async false
set_option autoImplicit false
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (r : ℝ)
  (ρ : Bool → ℝ) (φ : ASDGeometry.Complement S.completion → ℝ)
local notation "W₀" => (withWeight S ρ φ)
local notation "G₀" => (actualGeometryConditions_withWeight S hS ρ φ)
variable (B : GG41OriginalSelection x d n S hn anchor)
  (B' : GG41OriginalSelection x d n (withWeight S ρ φ) hn anchor)

open P037OriginalFlat P037ActualNative
open P037BandFields
local notation "jV" => InitialFibre x d W₀ G₀ hAb anchor
local notation "pD" => deck x d n S hS hAb pos anchor
local notation "qD" => deck x d n W₀ G₀ hAb pos anchor
local notation "act" => signedTransport x d S hS hAb anchor pD
local notation "act'" => signedTransport x d W₀ G₀ hAb anchor qD
open MeasureTheory Knot036.NativeGraph
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ContractRevision20261117.SourceForward0306
open scoped ContDiff

def plusResult (D : OriginalNativeAnalyticChannel.{0,u})
    (b : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
    (E : OriginalNativeAnalyticChannel.{0,u})
    (c : NativeAdjointLaws E.atlas E.atlasLaws E.colour E.adjoint) : Prop :=
    (piece D b).D.IsFredholm → (piece E c).D.IsFredholm ∧ (piece E c).D.index = (piece D b).D.index

theorem plus_switch (h : B'.g = B.g ∧ B'.sigma = B.sigma ∧ B'.nu = B.nu ∧
    B'.W = B.W ∧ B'.V = B.V ∧ B'.gamma = B.gamma) :
    plusResult (P043OutgoingPhysical.channel x d n hn W₀ G₀ hAb anchor B' qD r (-r)) (P043OutgoingPhysical.coefficientLaws x d n hn W₀ G₀ hAb anchor B' qD r (-r)) (P043OutgoingPhysical.channel x d n hn S hS hAb anchor B pD r (-r)) (P043OutgoingPhysical.coefficientLaws x d n hn S hS hAb anchor B pD r (-r)) := by
  rcases B with ⟨g,σ,ν,U,V,β,b⟩
  rcases B' with ⟨g',σ',ν',U',V',β',b'⟩
  change g'=g ∧ σ'=σ ∧ ν'=ν ∧ U'=U ∧ V'=V ∧ β'=β at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  let B : GG41OriginalSelection x d n S hn anchor := ⟨g',σ',ν',U',V',β',b⟩
  let B' : GG41OriginalSelection x d n W₀ hn anchor := ⟨g',σ',ν',U',V',β',b'⟩
  let D := P043OutgoingPhysical.channel x d n hn W₀ G₀ hAb anchor B' qD r (-r)
  let E := P043OutgoingPhysical.channel x d n hn S hS hAb anchor B pD r (-r)
  let P := asPaint D (P043OutgoingPhysical.coefficientLaws x d n hn W₀ G₀ hAb anchor B' qD r (-r))
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  let Q := asPaint E (P043OutgoingPhysical.coefficientLaws x d n hn S hS hAb anchor B pD r (-r))
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  let J := (switch x d n S hS hAb anchor ρ φ).symm
  letI := P037OutgoingAtlas.chartedSpace x d n hn W₀ anchor B'
  let hd := fun (i : D.atlas.Chart) (k : ZMod (D.atlas.order i)) (v : jV) =>
    reverse_switch x d n S hS hAb pos anchor ρ φ ((P043OutgoingPhysical.coverData x d n hn W₀ anchor B' G₀).localIndex i k) v
  let ha := fun (k : D.atlas.Arrow) (_z : D.atlas.Model) (v : jV) =>
    reverse_switch x d n S hS hAb pos anchor ρ φ (P043LocalQuotientAtlas.Arrow.shift k) v
  let hs := fun (i : D.atlas.Chart) (z : D.atlas.Model) (_hz : z ∈ D.atlas.domain i)
    (t : NativeAlternating 4 2 jV) => star_switch (D.metric.tensor i z) J t
  k036_bind (@Knot036.Recolour.compare.{0,u}) from_slots [
    D.Base,D.topology,D.atlas,D.colour,E.colour,D.colourNormed,D.colourInner,
    E.colourNormed,E.colourInner,D.metric,D.atlasLaws,P,Q,(fun _ : D.atlas.Chart => J),
    hd,ha,hs,D.t2,D.measurable,D.borel,D.dimension_four,D.measure,D.finite_on_compacts,D.weight]

#print axioms plusResult
#print axioms plus_switch
end Knot036.Recolour
end
