import SectorFinitePart
import DeckLocal036
import RecoverParallel036
import SymbolTransport036
import FamilyTurns036
import FixedTrace036
import K036CylinderIncoming
import K036CylinderOutgoing
import OutgoingEndGap
import IncomingEndGap
import KadBalance
import DeckIdentity
import ClosedFormula
import OriginalTerm036
import PatchDensity
import PhysicalNatural036
import AxisLimit036
import ActualHeat
import ActualLaurent
import BackgroundSeries
import BulkEight
import ActualOrbit036
import OriginalTurns036

set_option linter.unusedSectionVars false
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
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
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (N).D29.tensor.ordered 0
local notation "R₂" => (N).D29.tensor.alternating 2


open NativeFiniteJets NativeInvariantSmoothing
local notation "BL" => P053N12OriginalActualDifferentials.closedLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "P" => Knot036.NativeGraph.plain (CC) (BL)

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "piece" => Knot036.NativeGraph.graphPiece (CC) (P)
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion



local notation "FrameAt" => fun l : Label (A) =>
  P038Geometry.actualTangentFrameCLE w.Q.D8.metric (patch (A) l)


open Gaussian
local notation "Sel" => canonical_series x d n S hS hAb pos anchor hn w hR hphi mu

open P053.DeckReconstruction
local notation "SW" => srcWeight x d n S hS hAb pos anchor hn w hR
local notation "TW" => tgtWeight x d n S hS hAb pos anchor hn w hR
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

local notation "wt" => fun l : Label (A) => (((A).order (patch (A) l) : ℝ)⁻¹)
local notation "ap" => actual_off x d n S hS hAb pos anchor hn w hR
local notation "mov" => moving_patch x d n S hS hAb pos anchor hn w hR hphi mu
local notation "orb" => moving_sum x d n S hS hAb pos anchor hn w hR hphi mu
local notation "bare" => background_four x d n S hS hAb pos anchor hn w hR hphi mu
local notation "base" => fixed_coeff x d n S hS hAb pos anchor hn w hR hphi mu

def patch_total (l : Label (A)) : ℝ :=
  ∑ k ∈ Finset.univ.erase (0 : ZMod ((A).order (patch (A) l))), (ap) l k

local notation "off" => patch_total x d n S hS hAb pos anchor hn w hR

def off_total : ℝ := ∑ l : Label (A), (wt) l * (off) l
local notation "total" => off_total x d n S hS hAb pos anchor hn w hR

theorem patch_converges (l : Label (A)) :
    Tendsto (fun h => (mov) h l) (𝓝[>] (0:ℝ)) (𝓝 ((off) l)) := by
  let i := patch (A) l
  let fn₀ := fun k => ((Sel) l).sector ((A).deck i k) ((SW) i k) ((TW) i k)
  exact tendsto_finsetSum (f := fn₀) (a := (ap) l)
    (Finset.univ.erase (0 : ZMod ((A).order i)))
    (fun k hk => actual_off_limit x d n S hS hAb pos anchor hn w hR hphi mu l k
      (Finset.mem_erase.mp hk).1)

theorem moving_converges :
    Tendsto (orb) (𝓝[>] (0:ℝ)) (𝓝 (total)) := by
  exact tendsto_finsetSum (f := fun l h => (wt) l * (mov) h l) (a := fun l => (wt) l * (off) l)
    Finset.univ (fun l _ => (patch_converges x d n S hS hAb pos anchor hn w hR hphi mu l).const_mul
      ((wt) l))

theorem off_index :
    ((piece).D.index : ℝ) = (base) 4 + (total) ∧ ∀ j < 4, (base) j = 0 :=
  fixed_moving x d n S hS hAb pos anchor hn w hR hphi mu (total)
    (moving_converges x d n S hS hAb pos anchor hn w hR hphi mu)

theorem physical_index (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ((piece).D.index : ℝ) = (bare) + 8 * (∫ y,
      P044NativeKad.k_ad x d n S hS hAb pos anchor hn w.Q hR y ∂w.Q.mu) + (total) := by
  have h := (off_index x d n S hS hAb pos anchor hn w hR hphi mu).1
  have g := bulk_eight x d n S hS hAb pos anchor hn w hR hphi mu a
  exact h.trans (congrArg (fun z : ℝ => z + (total)) g)

#print axioms patch_total
#print axioms off_total
#print axioms patch_converges
#print axioms moving_converges
#print axioms off_index
#print axioms physical_index
end Knot036.Chart
end
