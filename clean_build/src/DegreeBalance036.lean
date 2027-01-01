import SingleEstimate
import NoOrbits036
import SurfaceGerms036
import ColourIntegral036
import PointwiseZeros036
import NormalLocal036
import UncolouredBalance036
import NormalDegree036
import TangentDegree036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 12288
set_option maxHeartbeats 2170000
set_option synthInstance.maxHeartbeats 420000
set_option linter.unusedSectionVars false
namespace Knot036.Neck
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.P043OriginalWeight
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure
open ActualReferencePairClosure ActualReferencePairFredholm
open P036OriginalTargetDensity P043OriginalProductCores
attribute [local instance] originalA07Add originalA07Module

open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P043NativeChannelCores P053N12OriginalCoreDefect
open Excision Excision.Piece
attribute [local instance] originalSourceAdd originalSourceModule originalTargetAdd originalTargetModule
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))
  (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
  (hD : actualGraphRealizes S 0 D0)

local notation "tau" => (capAttachmentAnchor x d).2
local notation "chosen26" => deck x d n S hS hAb pos anchor
local notation "ro" => GG29Construction.orderedData (originalNativeAtlas S)
  (OriginalNativeColour S) (originalNativeAdjoint S)
local notation "ra" => GG29Construction.alternatingData (originalNativeAtlas S)
  (OriginalNativeColour S) (originalNativeAdjoint S) 2
local notation "rate" => effectiveRate (reducible:=fun _ => True) (delta:=S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=chosen26)
  (reducible:=fun _ => True) (mu:=μ₀)
local notation "C" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=μ₀) (pos:=pos) (hReduction:=hR)
local notation "D" => P043N01ActualChannels.cylinders (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=chosen26)
  (hphi:=hphi) (mu:=μ₀)
local notation "capBL" => P053N12OriginalActualDifferentials.capLaws
  x d n S hS hAb anchor hn w chosen26 (reducible := fun _ => True) μ₀
local notation "closedBL" => P053N12OriginalActualDifferentials.closedLaws
  x d n S hS hAb pos anchor hn w hR hphi μ₀
local notation "cylBL" => P053N12OriginalActualDifferentials.cylinderLaws
  x d n S hS hAb anchor hn w chosen26 hphi μ₀
local notation "Caps" => (fun s : Bool => NativeGraph.piece (Cap s) (capBL s))
local notation "Cyl" => (fun s : Bool => NativeGraph.piece (D s) (cylBL s))

open Function
local notation "ic" => (((Caps) false).D.index + ((Caps) true).D.index)
local notation "closed" => NativeGraph.graphPiece (C) (NativeGraph.plain (C) (closedBL))
local notation "bulk" => Numbers.localNumber x d n hn S hS hAb pos anchor w hR


open Filter Topology MeasureTheory
local notation "trace0" => Chart.actual_trace x d n S hS hAb pos anchor hn w hR hphi μ₀


local notation "bare" => Chart.background_four x d n S hS hAb pos anchor hn w hR hphi μ₀
local notation "off" => Chart.off_total x d n S hS hAb pos anchor hn w hR

local notation "neutral" => (bare) + Chart.clear_total x d n S anchor hn w
local notation "tng" => Chart.tangent_total x d n S anchor hn w
local notation "nrm" => Chart.normal_total x d n S anchor hn w
local notation "cart" => Chart.colour_total x d n S hS hAb pos anchor hn w hR
local notation "refC" => P044CompactIntegral.C x d n S hS hAb
local notation "surf" => surfaceNumber x d n S hS hAb

local notation "t₀" => Chart.tangent_zeros x d n S anchor hn w
local notation "z₀" => Chart.normal_zeros x d n S anchor hn w

def degree_balance : Prop :=
  (∀ i, ((Caps) i).D.IsFredholm) →
    (neutral) + (t₀) +
      4 * (x.omega:ℝ) * (1-2*(x.omega:ℝ)) * ((z₀) + 4 * (positiveDoublePointCount d.disk : ℝ)) =
        1 + ((ic:ℤ) : ℝ)

private theorem replace_two_readings (V : Prop) (r t u z y c p b : ℝ)
    (ht : t = u) (hz : z = y) :
    (V → r + u + c * (y + p) = b) ↔ (V → r + t + c * (z + p) = b) := by
  rw [ht,hz]

theorem degree_iff_uncoloured (h3 : 2 < n) :
    degree_balance x d n S hS hAb pos anchor hn w hR hphi ↔
    uncoloured_balance x d n S hS hAb pos anchor hn w hR hphi := by
  have hs := Chart.total_boundary_rows x d n S anchor hn w h3
  have ht := hs.1.trans (Chart.tangent_count x d n S anchor hn w h3)
  have hz := hs.2.trans (Chart.normal_count x d n S anchor hn w h3)
  k036_bind replace_two_readings from_slots
    [(∀ i, ((Caps) i).D.IsFredholm), (neutral), (tng), (t₀), (nrm), (z₀),
     4 * (x.omega:ℝ) * (1-2*(x.omega:ℝ)), 4 * (positiveDoublePointCount d.disk : ℝ),
     1 + ((ic:ℤ) : ℝ), ht, hz]

#print axioms degree_balance
#print axioms degree_iff_uncoloured
end Knot036.Neck
end
