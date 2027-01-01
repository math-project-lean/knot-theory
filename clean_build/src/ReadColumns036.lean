import SmoothSplit036
import TwoSupport036
import CapRetract036
import SectorLift036
import ExtendClosed036
import SigmaCap036
import ExitAct036
import Gather036
import SendTwo036
import TraceTerm036
import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import TrivialKernel036
import SlidePoint036
import SignedWedge036
import AngularLocations036
import AbsolutePair036
import ChangeMark036
import LiftingForms036
import OneTest036
import SurfaceJoin036
import CapColour036
import SectionPath036
import ClassEquivalence036
import ClockNormalization036
import ComposeGerms036
import ProjectedWedge036
import NativeChain036
import SurfaceRep036
import TestCoefficient036
import RawSquare036
import RawTest036
import TopPatch036
import TwoThom036
import OriginShift036
import ModelPairing036
import TwoLinearAction036
import PolarLifting036
import CrossInduction036
import CastTwo036
import FrameMarked036
import AngularLeg036
import UnitCup036
import ChartRay036
import ChartDivergence036
import StereoSlope036
import ExceptionalMatrix036
import RealTopCup036
import RationalAW036
import BallAngles036
import RatKronecker036
import EntryVolume036
import ChannelLaws036
import PlusPhysical036
import LocalOrthogonal036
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

open SC36P035 Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.Classical
variable (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
local notation "VV" => InitialFibre x d S hS hAb anchor
local notation "JC" => assembleCap x d n S hS hAb anchor
local notation "deck₀" => deck x d n S hS hAb pos anchor
local notation "actC" => signedTransport x d S hS hAb anchor (deck₀)
local notation "χ₁" => fun k : ZMod n => zeta x ^ k.val
local notation "χ₀" => fun _ : ZMod n => (1 : ℂ)

def root_column : ℂ →L[ℝ] VV := (JC).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
def root_read : VV →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (JC).symm.toContinuousLinearMap
def axis_read : VV →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (JC).symm.toContinuousLinearMap)
local notation "Q₁" => root_read x d n S hS anchor hAb
local notation "Q₀" => axis_read x d n S hS anchor hAb
local notation "col" => root_column x d n S hS anchor hAb

theorem column_shift (k : ZMod n) (w : ℂ) :
    (actC) k ((col) w) = (col) ((χ₁) k * w) :=
  assemble_action x d n S hS hAb pos anchor k (0,w)

theorem root_shift (k : ZMod n) (v : VV) :
    (Q₁) ((actC) k v) = (χ₁) k * (Q₁) v :=
  congrArg Prod.snd (split_action x d n S hS hAb pos anchor k v)

theorem axis_shift (k : ZMod n) (v : VV) :
    (Q₀) ((actC) k v) = (χ₀) k * (Q₀) v := by
  change (((JC).symm ((actC) k v)).1 : ℂ) = 1 * (Q₀) v
  rw [split_action,one_mul]; rfl

theorem read_column (z : ℂ) : (Q₀) ((col) z) = 0 ∧ (Q₁) ((col) z) = z := by
  change (((JC).symm ((JC) (0,z))).1 : ℂ) = 0 ∧ ((JC).symm ((JC) (0,z))).2 = z
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact ⟨Complex.ofReal_zero,rfl⟩

theorem component_sum (v w : VV) : inner ℝ v w =
    inner ℝ ((Q₀) v) ((Q₀) w) + inner ℝ ((Q₁) v) ((Q₁) w) := by
  have he := assemble_inner x d n S hS hAb anchor ((JC).symm v) ((JC).symm w)
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply] at he
  refine he.trans (congrArg (fun t : ℝ => t + inner ℝ ((Q₁) v) ((Q₁) w)) ?_)
  change _ = inner ℝ (((JC).symm v).1 : ℂ) (((JC).symm w).1 : ℂ)
  have ht (a b : ℝ) : a * b = inner ℝ (a:ℂ) (b:ℂ) := by
    have hs (c : ℝ) : (c:ℂ) = c • (1:ℂ) := by simp
    rw [hs a,hs b,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_one,one_pow,mul_one]
  exact ht _ _

#print axioms root_column
#print axioms root_read
#print axioms axis_read
#print axioms column_shift
#print axioms root_shift
#print axioms axis_shift
#print axioms read_column
#print axioms component_sum
end Knot036.Tail
end
