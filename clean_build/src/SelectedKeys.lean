import K036TargetReadbacks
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
import P053FirstJetCoercivity
import P053IncomingAdjointReadback
import P053N12OriginalNativeCompleteness
import P053OutgoingAdjointReadback
import P037OriginalCalibratedCopyData
import P053IncomingBallChartMeasure
import P053IncomingCylinderOrientation
import P053N12CompactWeightSameQReadbacks
import P053N12OriginalActualWeightMatching
import P053ProductCoefficientReadback
import P053RefinedHodgeDescent
import P053TailChartMeasure
import OriginalProductInstances
import P053N12OriginalChannelDifferential
import P053OrientedChartMeasure
import P053RefinedCoarseSquare
import P053RefinedSignedCore
import RotationIndex
import K036ForwardSource
import P053N12OriginalCoreDefect
import K036PhysicalMixed
import CanonicalOutput
import SelectedDetection
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600
open Set Function Filter Topology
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
variable (s : P043RotationSelectedTarget.TargetCore x d n S hS hAb anchor hn w pos hR)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7
local notation "HH" => originalSelectedHodge x d n S hS hAb anchor hn w.Q


open SourceActualTwoCapCompact001 P043GlobalAddedChartEnergy
variable [NeZero n]
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "bcore" => baseCore x d n S hn anchor w hS hAb pos hR
local notation "dataS" => scalarData x d n S hS hAb anchor hn w pos hR s
local notation "dataT" => twoData x d n S hS hAb anchor hn w pos hR s
local notation "incl" => NativeTargetJets.alternatingCoreToOrdered ((P).D29.tensor.alternating 2)
  ((P).D29.tensor.ordered 2)

theorem generic_read {r : ℕ} (t : Data (QF) r) (i : w.Q.D7.native.Chart)
    (z : E4) (hz : z ∈ w.Q.D7.native.domain i) (v : Fin r → E4) :
    e i (((bcore) r t.value t.smooth (fun A z hz v => t.covariant A z hz v)).val i z v) =
    t.value (w.Q.D7.charts.finite.index i) z v := by
  k036_done P043RotationSelectedTensorCore.family_read x d n S hS hAb anchor hn
    w.Q.D7 r t.value i z hz v

theorem base_zero :
    (bcore) 0 (dataS).value (dataS).smooth (fun A z hz v => (dataS).covariant A z hz v) = s.1 := by
  apply NativeCompactCore.ext_on
  intro i z hz
  apply ContinuousMultilinearMap.ext
  intro v
  apply (e i).injective
  have hv : v = Fin.elim0 := Subsingleton.elim _ _
  have h := generic_read x d n S hS hAb anchor hn w pos hR (dataS) i z hz Fin.elim0
  have h' := scalarData_read x d n S hS hAb anchor hn w pos hR s
    (w.Q.D7.charts.finite.index i) z Fin.elim0
  have h'' := full_zero_read x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29 (HH)
    s w.Q.g w.Q.D5 i z hz
  subst v
  k036_done h.trans (h'.trans h'')

theorem base_two :
    (bcore) 2 (dataT).value (dataT).smooth (fun A z hz v => (dataT).covariant A z hz v) =
      (incl) s.2.val := by
  apply NativeCompactCore.ext_on
  intro i z hz
  apply ContinuousMultilinearMap.ext
  intro v
  apply (e i).injective
  have h := generic_read x d n S hS hAb anchor hn w pos hR (dataT) i z hz v
  have h' := twoData_read x d n S hS hAb anchor hn w pos hR s
    (w.Q.D7.charts.finite.index i) z v
  have h'' := full_two_read x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29 (HH)
    s w.Q.g w.Q.D5 i z hz
  k036_done h.trans (h'.trans (congrArg (fun a : NativeAlternating 4 2 AdjointModel => a v) h''))

#print axioms generic_read
#print axioms base_zero
#print axioms base_two
end Knot036.SelectedOutput
end
