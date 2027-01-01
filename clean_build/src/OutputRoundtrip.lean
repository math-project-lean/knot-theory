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
import SelectedDetection
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1950000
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

local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7
local notation "HH" => originalSelectedHodge x d n S hS hAb anchor hn w.Q

variable (v : SourceSection x d n S hn w.Q.D7.charts.beta
    (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)
    (Normalized809Index x d n S) id)
  (h0 : ∀ i, ContDiffOn ℝ ∞ (v.scalar i)
    (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (h2 : ∀ i, ContDiffOn ℝ ∞ (v.two i)
    (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hd : ∀ i z, z ∈ (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain →
    calibratedHodge nativeBasis (sourceTensor x d n S hn anchor w hS i z) 1 (v.two i z) = v.two i z)
local notation "core" => P043RotationSelectedTarget.core x d n S hS hAb anchor hn w pos hR v h0 h2 hd
local notation "allV" => full x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29 (HH) (core)

theorem lift_scalar (i : w.Q.D7.native.Chart) (z : E4) (hz : z ∈ w.Q.D7.native.domain i) :
    e i ((core).1.val i z Fin.elim0) = v.scalar (w.Q.D7.charts.finite.index i) z := by
  letI : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
    P043RotationSelectedTarget.selectedTargetAttachmentCompactSpace x d n S
  have h := P043RotationSelectedOrdered.core_read x d n S hS hAb anchor hn
    w.Q.D7 (P).D28 (P).D29 (P043RotationFullOrderedSection.scalar v h0)
    univ isCompact_univ (fun _ _ _ hp => False.elim (hp (mem_univ _))) i z hz Fin.elim0
  k036_done h.trans (P043RotationFullOrderedSection.scalar_read v h0 _ z Fin.elim0)

theorem lift_two (i : w.Q.D7.native.Chart) (z : E4) (hz : z ∈ w.Q.D7.native.domain i)
    (u : Fin 2 → E4) :
    e i ((core).2.val.val i z u) = v.two (w.Q.D7.charts.finite.index i) z u := by
  have h := P043RotationSelectedTarget.two_read x d n S hS hAb anchor hn w pos hR v h2 i z hz
  have he := congrArg (fun a : NativeAlternating 4 2 (F i) => e i (a u)) h
  k036_done he.trans ((e i).apply_symm_apply (v.two (w.Q.D7.charts.finite.index i) z u))

theorem rebuild (i : Normalized809Index x d n S) (z : E4)
    (hz : z ∈ (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain) :
    (allV).scalar i z = v.scalar i z ∧ (allV).two i z = v.two i z := by
  have hdom := P043RotationSelectedSource.sourceDomain_all x d n S hn
    w.Q.D7 w.Q.g w.Q.D5 i z hz
  k036_bind (canonical_agree x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29 (HH))
    from_slots [(core),v,lift_scalar x d n S hS hAb anchor hn w pos hR v h0 h2 hd,
      lift_two x d n S hS hAb anchor hn w pos hR v h0 h2 hd,i,z,hz,hdom]

#print axioms lift_scalar
#print axioms lift_two
#print axioms rebuild
end Knot036.SelectedOutput
end
