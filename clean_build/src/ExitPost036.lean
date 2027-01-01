import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import SliceGreen036
import AddedMove
import AlignNorm036
import CorrectedDet036
import CapGram036
import SupportedDeck036
import SignedGerm036
import CapExtension036
import InteriorPoint036
import SheetNeighbors036
import NegativeEither036
import AdjacentSign036
import NorthFrame036
import ClosedCoreDiagonal
import PeriodExact036
import PeriodSum036
import OrderedSlope036
import PositiveChart036
import RationalAbs036
import TwoLog036
import MiddleSign036
import RationalReps036
import CastRead036
import RawTests036
import ThomSign036
import ChainSupport036
import ConeRegularSite036
import SurfaceMarks036
import TopAdditive036
import FinitePositive036
import CoherentSign036
import LiftIndependence036
import SmallPrism036
import PrismAffine036
import VolumeWitness036
import TestDensity036
import PairRepresentative036
import SquareRead036
import SheetOrigin036
import ReadSupport036
import SegmentEdge036
import LegGeometry036
import PolarSlide036
import TestStokes036
import NativeDifferential036
import PolePairs036
import GaussDegree036
import GlobalStokes036
import ConjugateD036
import ReadColumns036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry


open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open P037NativeAtlas P037ActualNative P037OriginalFlat P037IncomingGeometry P037IncomingAuxiliary
open Geometry.GG41Original GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P053 SourcePositiveMetricGram
open Manifold
open scoped Manifold
open P037IncomingShort P037Postings Geometry.GG26CanonicalFibre P036OriginalTargetDensity
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open P037SameWitness Knot036.Neck
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "OO" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "c₂" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩
local instance : MeasurableSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := ⟨rfl⟩


local notation "F" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "nc" => P043OutgoingPhysical.charts x d n hn S anchor B hS
local notation "D₂" => P043OutgoingPhysical.coverData x d n hn S anchor B hS
local notation "sel" => P043OutgoingPhysical.ChartIndex x d n hn S anchor B hS

local notation "smoothO" => P037OutgoingAtlas.smoothManifold x d n hn S anchor B hS

open SC36P035 Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.Classical
variable (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
local notation "VV" => InitialFibre x d S hS hAb anchor
local notation "deck₀" => deck x d n S hS hAb pos anchor
local notation "χ₁" => fun k : ZMod n => zeta x ^ k.val

local notation "col" => root_column x d n S hS anchor hAb
local notation "Cout" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B (deck₀) 0 (-0)

theorem exit_post {J : Type*} [AddCommGroup J] [Module ℝ J] :
    letI := c₂; letI := smoothO
    ∀ g : J →ₗ[ℝ] NForm OO 2,
      (∀ u, pb ((F) 1).contMDiff 2 (g u) = zeta x • g u) →
      (∀ u, IsCompact (supportF (g u))) →
      ∃ t : J →ₗ[ℝ] (Cout).TargetCore, ∀ u (i : sel) z, z ∈ ((nc) i).target →
        targetField (Cout) (t u) i z =
          (0,plus_phys (Cout) i z ((col).compContinuousAlternatingMap
            (coord ((nc) i) (g u).val z))) := by
  letI := c₂
  letI := smoothO
  intro g h hk
  have hpow (u) := fun k => pull_power (nc) (F) (D₂) (g u) (zeta x) (h u) k
  let s := send2 (nc) (F) (D₂) (W := VV) (B':=(Cout).adjoint) (Cout).alternating2
    (col) (χ₁) g hpow hk
    (fun i k w => column_shift x d n S hS anchor hAb pos ((D₂).localIndex i k) w)
    (fun l _ w => column_shift x d n S hS anchor hAb pos l.shift w)
  refine ⟨(send_phys (Cout)).comp s,?_⟩
  intro u i z hz
  refine (send_value (Cout) (s u) i z).trans ?_
  exact congrArg (fun a => ((0 : VV),plus_phys (Cout) i z a)) (embed2_at (nc) (col) (g u) i z hz)

#print axioms exit_post
end Knot036.Tail
end
