import FastBound
import LocalPair
import P053N12OriginalNativeCompleteness
import P044SurfaceExtension
import P037SameOriginalWitness
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10600

open Set Filter Topology MeasureTheory
open scoped Topology ContDiff

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "A" => w.Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (N).D29.tensor.ordered 0
local notation "R₂" => (N).D29.tensor.alternating 2


open NativeFiniteJets NativeInvariantSmoothing

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion



local notation "FrameAt" => fun l : Label (A) =>
  P038Geometry.actualTangentFrameCLE w.Q.D8.metric (patch (A) l)



local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix

open Real P030Original Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG06.Rescue809
open KnotHolonomy.ContractRevision20261109 SourceActualDeckCharacter SourceAdjointTrace SourceHeatFourierBridge SourceFiniteFourier
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open P026Curvature

local notation "site" => w.Q.D7.charts.finite.index

open Manifold
open P044SurfaceExtension
open scoped Manifold
local notation "onΣ" => Retained x d n S
local notation "gΣ" => retained950NativeGauge

open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeAxisCurvatureUniqueness
open KnotHolonomy.ContractRevision20261029 ActualNormalChartThomIntegral ActualNormalSurfaceOrientation
open KnotHolonomy.ContractRevision20261025


open GP031050 GP031047 Geometry.GG02.FieldTransport809
local notation "atIn" => retainedInDivisor x d S.completion

open SourceOpenCollarGluing
open KnotHolonomy.Dots.Development.ImmersedCobordism
open EndpointIndexContracts
local notation "left₀" => leftInclusion (actualTwoCapOverlap x d S.completion)

open Geometry.GG02.NormalizedFamily809 Outgoing809

theorem outgoing_left_point (q : actual962FullPiece x d n) (v : Plane) :
    actual962SameX x d n S hn q v ∈ Set.range (left₀) := by
  let p := actual962PiecePoint x d n q (actual962Chart x d n hn q v)
  exact ⟨Sum.inl p,rfl⟩

theorem outgoing_left (q : actual962FullPiece x d n) (v : Plane) :
    (actual966ChartAt x d n S hn q).projection v ∈ Set.range (left₀) := by
  rcases q with ⟨e | a,h⟩
  · k036_done outgoing_left_point x d n S hn ⟨.inl e,h⟩ v
  · k036_done outgoing_left_point x d n S hn ⟨.inr a,h⟩ v

theorem cap_native_image (β : ℝ) (j : Normalized809Index x d n S)
    (hj : isCapIndex x d S j) (v : Plane) :
    (normalized809Family x d n S hn β j).projection v ∈ Set.range (left₀) := by
  rcases j with q | (a | r)
  · let oq := OriginalWeight809.outgoing809SignData x d n S hn q
    let t := OriginalWeight809.actual950OutgoingWeight x d n hn q oq.center
    k036_done outgoing_left x d n S hn q ((gΣ t).symm v)
  · exact ⟨Sum.inr
      ((SourceActualIncomingBallNative001.incomingNativeBallMap n)
        (Geometry.GG02.incoming863InverseChart a v)),rfl⟩
  · exact False.elim hj

theorem sites_divisor_cases (j : Normalized809Index x d n S)
    (v : Plane)
    (hv : v ∈ actual949NativeAxis x d n S (normalized809Origin x d n S j)) :
    isCapIndex x d S j ∨
      ∃ (s : Completion.Surface d.disk) (a : retained949Domain x d n S s),
        j = .inr (.inr (.inl ⟨s,a⟩)) := by
  rcases j with q | (q | (⟨s,a⟩ | q))
  · exact .inl trivial
  · exact .inl trivial
  · exact .inr ⟨s,a,rfl⟩
  · exact False.elim hv

theorem site_over_surface (i : (A).Chart) (z : Plane) (hz : z ∈ (A).domain i)
    (r : (onΣ)) (hp : (A).projection i z = ((atIn) r).val) :
    ((atIn) r).val ∈ Set.range (left₀) ∨
      ∃ (s : Completion.Surface d.disk) (a : retained949Domain x d n S s),
        (site) i = .inr (.inr (.inl ⟨s,a⟩)) := by
  have hd : (w.Q.D7.charts.chart i).projection z ∈
      SourceActualTwoCapDivisor001.actualTwoCapDivisor x d S.completion := by
    change (A).projection i z ∈ _
    rw [hp,← GP031045ReadbackV2.original_physical_divisor_eq_registered]
    exact ((atIn) r).property
  have ha := (w.Q.D7.charts.axis_exact i z hz).mp hd
  exact (sites_divisor_cases x d n S ((site) i) z ha).imp
    (fun hc => Eq.mp (congrArg (fun v => v ∈ Set.range (left₀)) hp)
      (cap_native_image x d n S hn w.Q.D7.charts.beta ((site) i) hc z)) id

theorem retained_order (i : (A).Chart)
    (s : Completion.Surface d.disk) (a : retained949Domain x d n S s)
    (hi : (site) i = .inr (.inr (.inl ⟨s,a⟩))) : (A).order i = n := by
  change (normalized809Family x d n S hn w.Q.D7.charts.beta ((site) i)).order = n
  exact congrArg (fun j : Normalized809Index x d n S =>
    (normalized809Family x d n S hn w.Q.D7.charts.beta j).order) hi

#print axioms outgoing_left_point
#print axioms outgoing_left
#print axioms cap_native_image
#print axioms sites_divisor_cases
#print axioms site_over_surface
#print axioms retained_order
end Knot036.Chart
end
