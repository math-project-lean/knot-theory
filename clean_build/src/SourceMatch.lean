import SlotMove
import PostedInputs
import DeckCollapse
import ScaleChart
import OrderedPhysicalPair
import ChartBalance
import GridIsometry
import ReferenceCount
import SourcePosting
import K036OutgoingMixed
import OrdinaryFirst
import RegularEndExtension
import AddedFirst
import RadialPositive
import PhysicalTrace
import IncomingPosting
import RightCapRead
import RadialMetric
import EndRawFirst
import PhysicalEnergyLaw
import CapCoefficients
import EndZone
import OutgoingPosting
import CapGMatch
import SelectedFull
import IncomingCentre
import CapSupport
import AddedStar
import LeftCapRead
import PostedReturn
import EndHodgeRead
import ClosedSourceValues
import Unweight
import PullOne

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 11000

open Set Filter Topology MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre
open P036OriginalTargetDensity P037SameWitness P053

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
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "inv" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "physical" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR
local notation "rows" => srcRows x d n S hS hAb pos anchor hn w hR hphi mu
local notation "metric" => w.Q.D8.metric
local notation "Col" => (CC).colour
local notation "Raw" => (fun j => NativeOrdered 4 1 ((CC).colour j))
local notation "Trans" => (GG29Construction.orderedData (A) (Col) (CC).adjoint 1).toNativeLinearTransport


theorem source_match (i : (A).Chart) (s t : (CC).SourceCore)
    (v : E4 → EuclideanSpace ℝ (Fin 12))
    (ht : t.val i = P038NativePacket.average (A) (fun j => NativeOrdered 4 1 ((CC).colour j))
      ((CC).ordered 1).toNativeLinearTransport i (fun z => (inv) i z (v z)))
    (hi : Integrable (fun z => inner ℝ ((rows) i s z) (v z))
      (volume.restrict ((A).domain i))) :
    (∫ z in (A).domain i, inner ℝ ((rows) i s z) ((rows) i t z)) =
      ∫ z in (A).domain i, inner ℝ ((rows) i s z) (v z) := by
  let ν := volume.restrict ((A).domain i)
  let μ := DeckPhysicalMeasure.chartMeasure (A) (metric) i
  let ρ := DeckPhysicalMeasure.density (A) (metric) i
  let P (z : E4) := DeckPhysicalPairing.orderedPairingCLM (A) (Col) (metric) i z 1
  let f (z : E4) := (inv) i z (v z)
  let L (z : E4) := P z (s.val i z) (t.val i z)
  let R (z : E4) := P z (s.val i z) (f z)
  let L₀ (z : E4) := inner ℝ ((rows) i s z) ((rows) i t z)
  let R₀ (z : E4) := inner ℝ ((rows) i s z) (v z)
  have hOpen := ((A).domain_open i).measurableSet
  have hDom : ∀ᵐ z ∂ν, z ∈ (A).domain i := ae_restrict_mem hOpen
  have hMeas : AEMeasurable ρ ν :=
    ((DeckPhysicalMeasure.density_continuous (A) (metric) i).aestronglyMeasurable hOpen).aemeasurable
  have hNonneg : ∀ᵐ z ∂ν, 0 ≤ ρ z :=
    ae_of_all _ (DeckPhysicalMeasure.density_nonneg (A) (metric) i)
  have hDensity (z : E4) : ρ z = Analytic.W04.originalDensity x d n S anchor hn w.Q i z :=
    rfl
  have hPair (z : E4) (hz : z ∈ (A).domain i) (b : Raw i) :
      ρ z * P z (s.val i z) b = inner ℝ ((rows) i s z) ((physical) i z b) := by
    have hPhysical := ordered_physical_pair x d n S hS hAb pos anchor hn w.Q hR i z hz (s.val i z) b
    exact (congrArg (fun c : ℝ => c * P z (s.val i z) b) (hDensity z)).trans hPhysical
  have hLeft : ∀ᵐ z ∂ν, ρ z * L z = L₀ z :=
    hDom.mono (fun z hz => hPair z hz (t.val i z))
  have hRight : ∀ᵐ z ∂ν, ρ z * R z = R₀ z := by
    filter_upwards [hDom] with z hz
    have hInv := P038Geometry.originalPhysicalSource_source_inverse
      x d n S hS hAb pos anchor hn w.Q hR i z hz (v z)
    exact (hPair z hz (f z)).trans
      (congrArg (fun b : EuclideanSpace ℝ (Fin 12) => inner ℝ ((rows) i s z) b) hInv)
  have hMeasureL := density_transport ν ρ L L₀ hMeas hNonneg hLeft
  have hMeasureR := density_transport ν ρ R R₀ hMeas hNonneg hRight
  have hint : Integrable R μ := hMeasureR.1.mpr hi

  have hEqv : ∀ k, ∀ z ∈ (A).domain i,
      s.val i ((A).deck i k z) = (Trans).deck i k z (s.val i z) := by
    intro k z hz
    k036_done (NativeCompactCore.core_compatible s).1 i k z hz
  have hBL := P053N12OriginalActualDifferentials.closedLaws x d n S hS hAb pos anchor hn w hR hphi mu
  let avg := P038NativePacket.average (A) (Raw) (Trans) i f
  have hRead (z : E4) : t.val i z = avg z := by
    k036_done congrFun ht z
  have hCollapse := collapse_ordered (A) (CC).atlasLaws (Col) (CC).adjoint hBL (metric) i 1
    (s.val i) f hEqv hint
  calc
    _ = ∫ z, L z ∂μ := hMeasureL.2.symm
    _ = ∫ z, P z (s.val i z) (avg z) ∂μ :=
      integral_congr_ae (ae_of_all _ fun z => congrArg (fun b : Raw i => P z (s.val i z) b) (hRead z))
    _ = ∫ z, R z ∂μ := hCollapse
    _ = _ := hMeasureR.2

#print axioms source_match
end Knot036.Chart
