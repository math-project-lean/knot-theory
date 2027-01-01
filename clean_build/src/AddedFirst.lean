import TailEntry
import WeightedMass
import SevenErrors
import TwoEndTests
import ChartGradient
import NaturalLine
import CoreArrow
import CalibratedInverse
import MetricSymbol
import P043WeightedCapCylinderMatching
import P043WeightedCompactCapGeometry
import OriginalTargetTail
import RecoverAlternating
import NativePairNorm
import K036SourceInverse
import CylinderTravelEscape
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

set_option linter.unusedSectionVars false

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 12288

open Set
namespace Knot036.Added

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction P026Connection
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
  SourceActualTwoCapCompact001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeFiniteJets

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "D7" j:arg => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j:arg => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "D28" j:arg => P043GlobalAddedChartData.D28 x d n S hn anchor w hS hAb pos hR j
local notation "D29" j:arg => P043GlobalAddedChartData.D29 x d n S hn anchor w hS hAb pos hR j
local notation "D31" j:arg => P043GlobalAddedChartData.D31 x d n S hn anchor w hS hAb pos hR j
local notation "FA" j:arg => selectedFibre x d n S hS hAb anchor hn (D7 j)
local notation "CA" j:arg => D01NativeCore.originalCoefficients (D7 j).native (D8 j).metric (FA j)
  (selectedCoefficients x d S hS hAb anchor hn (D7 j))
local notation "enc" j:arg => selectedCoordinates x d n S hS hAb anchor hn (D7 j)
local notation "idx" j:arg => (D7 j).charts.finite.index
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR


theorem first_arrow (j : Normalized809Index x d n S)
    (s : NativeCompactCore.Core (D7 j).native (fun k => NativeOrdered 4 1 ((FA j) k))
      ((D29 j).tensor.ordered 1).toNativeLinearTransport)
    (a : (D7 j).native.Arrow) (z : E4) (hz : z ∈ (D7 j).native.arrowDomain a)
    (k l : (D7 j).native.Chart) (hk : (D7 j).native.sourceChart a = k)
    (hl : (D7 j).native.targetChart a = l) (v : Fin 2 → E4) :
    (enc j) l (orderedCovariantTensorJet (CA j) s 1 l ((D7 j).native.arrow a z)
      (fun t => (D7 j).native.derivative a z (v t))) =
      (QF).E (P026FullBundle.selectedArrow x d n S hn (D7 j) a ((idx j) k) ((idx j) l)
        (congrArg (idx j) hk) (congrArg (idx j) hl)) z
        ((enc j) k (orderedCovariantTensorJet (CA j) s 1 k z v)) := by
  subst k
  subst l
  let src := (D7 j).native.sourceChart a
  let dst := (D7 j).native.targetChart a
  let p := (D7 j).native.arrow a z
  let dirs := fun t : Fin 2 => (D7 j).native.derivative a z (v t)
  let F := P026FullBundle.selectedArrow x d n S hn (D7 j) a
    ((idx j) src) ((idx j) dst) rfl rfl
  let input : (FA j) src := orderedCovariantTensor (CA j) src (s.val src) z v
  let output : (FA j) dst := orderedCovariantTensor (CA j) dst (s.val dst) p dirs
  have hLaw := P043GlobalCovariantArrow.first_arrow (D7 j).native (D8 j).metric (FA j)
    ((D28 j).model.native hS hAb)
    (selectedCoefficients x d S hS hAb anchor hn (D7 j)) (D31 j)
  have hTransport : output =
      (((D28 j).model.native hS hAb).transition a z) input := by
    k036_done Knot036.Cutoff.core_first (R := (D29 j).tensor.ordered 1) (CA j) s hLaw a z hz v
  have hModel : (((D28 j).model.native hS hAb).transition a z) input =
      ((enc j) dst).symm ((QF).E F z ((enc j) src input)) := by
    k036_done P026Connection.coordinateIsometry_apply ((enc j) src) ((enc j) dst) ((QF).E F z) input
  have hCoordinates := (congrArg (fun b : (FA j) dst => (enc j) dst b)
    (hTransport.trans hModel)).trans (((enc j) dst).apply_symm_apply ((QF).E F z ((enc j) src input)))
  have hLeft := congrArg (fun T : NativeOrdered 4 2 ((FA j) dst) => (enc j) dst (T dirs))
    (Knot036.Cutoff.core_jet_one (R := (D29 j).tensor.ordered 1) (CA j) s dst p)
  have hRight := congrArg (fun T : NativeOrdered 4 2 ((FA j) src) => (QF).E F z ((enc j) src (T v)))
    (Knot036.Cutoff.core_jet_one (R := (D29 j).tensor.ordered 1) (CA j) s src z)
  k036_done hLeft.trans (hCoordinates.trans hRight.symm)

#print axioms first_arrow


end Knot036.Added
end
