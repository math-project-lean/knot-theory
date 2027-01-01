import NeutralCore036
import KnotHolonomy.ContractRevision20261029.NativeNormalTopFormPullback
import KnotHolonomy.ContractRevision20261030.ActualRegularOriginalHighFredholm
import ColumnDiagonal
import CurvatureSums
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A12
import Lean.Elab.BuiltinCommand
import Lean.Elab.Term
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.Map
import P043OriginalProductCores
import P053FirstJetCoercivity
import P053IncomingAdjointReadback
import P053N12OriginalActualChannels
import P053N12OriginalNativeCompleteness
import P053OutgoingAdjointReadback
import P037IncomingSourceOrientation
import P037OriginalCalibratedCopyData
import P037OutgoingSourceOrientation
import P053IncomingBallChartMeasure
import P053IncomingCylinderOrientation
import P053N12CompactWeightSameQReadbacks
import P053N12OriginalActualWeightMatching
import P053ProductCoefficientReadback
import P053RefinedHodgeDescent
import P053TailChartMeasure
import OriginalProductInstances
import P053E29OriginalLocalCore
import P053E29OriginalRestrictedCore
import P053N12OriginalChannelDifferential
import P053OrientedChartMeasure
import P053RefinedCoarseSquare
import P053RefinedSignedCore
import RotationIndex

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

open Set
open Filter
open Topology
open MeasureTheory
open scoped Topology ContDiff

namespace Knot036.Clear
open Knot036.Trivial

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013
open FloerObjects
open ASDGeometry
open ASDAdjoint
open ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts
open SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110
open SourceActualTwoCapGluing001
open SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02
open Geometry.GG26CanonicalFibre
open GG28Construction
open P036OriginalTargetDensity
open P037SameWitness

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

local notation "B₀" => neutral (N).D28.native
local notation "star" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q

def clearTensor := GG29Construction.TensorData.ofNative (A) w.Q.D7.laws (F) (B₀)
  (neutral_laws (N).D28.native w.Q.D7.laws)

theorem clearStar :
    NativeHodgeTwoLaws (A) (F) (B₀)
      (GG29Construction.alternatingData (A) (F) (B₀) 2) (star) := by
  k036_done P030ExactHodge.selectedHodgeTwoLaws x d n S hn w.Q.g w.Q.D7 w.Q.D8
    (F) (B₀) (GG29Construction.alternatingData (A) (F) (B₀) 2)

def clearChannel (_phi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible) (_mu : Bool → ℝ) : OriginalNativeAnalyticChannel.{0,u} := by
  exact plain_channel (P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w _phi _mu hR) (by k036_done clearStar x d n S hS hAb pos anchor hn w hR)

local notation "Flat" => clearChannel x d n S hS hAb pos anchor hn w hR hphi mu

theorem clearLaws :
    NativeAdjointLaws (Flat).atlas (Flat).atlasLaws (Flat).colour (Flat).adjoint := by
  k036_done neutral_laws (N).D28.native w.Q.D7.laws

#print axioms clearTensor
#print axioms clearStar
#print axioms clearChannel
#print axioms clearLaws
end Knot036.Clear
end
