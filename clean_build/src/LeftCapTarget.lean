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
import LeftCapRead
import NativeTargetBack
import CanonicalOutput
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
local notation "HH" => originalSelectedHodge x d n S hS hAb anchor hn w.Q
local notation "outF" => full x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29 (HH) s


open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open Geometry.GG02.Incoming809 Geometry.GG26CanonicalFibre
open SourceActualIncomingUnknotCollar001
open P037SameWitness P037OriginalFlat P037NativeCapArrows
open P043RotationIncomingInverseSupport
open P043RotationPhysicalCutoff
open Knot036.Back
variable [NeZero n] (D26 : GG26Data x d S hS hAb anchor)
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "F" => initialFrame S hS hAb anchor
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local notation "v2" => twoData x d n S hS hAb anchor hn w pos hR s
local notation "v0" => scalarData x d n S hS hAb anchor hn w pos hR s
local notation "cL" => capLeft x d n S hS hAb anchor hn w pos hR
local notation "gq" => P043IncomingPhysicalMetric.metric x d n hn S anchor w.B hS

variable (δ : ℝ)
local notation "U" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 δ (-δ)
local notation "left₂" => ((cL) (v2) D26 leftCenter)
local notation "left₀" => ((cL) (v0) D26 leftCenter)
local notation "tr" => (F).toContinuousLinearEquiv.toContinuousLinearMap
local notation "j₀" => (Sum.inr (Sum.inl leftCenter) : Normalized809Index x d n S)

theorem left_two_sd (z : E4) :
    ∃ a : NativeAlternating 4 2 (V), (left₂).val () z = a.toContinuousMultilinearMap ∧
      calibratedHodge nativeBasis ((gq).tensor () z) 1 a = a := by
  by_cases hz : z ∈ (incoming949Chart x d n S hn leftCenter).domain
  · let b := (outF).two (j₀) z
    let a := (tr).compContinuousAlternatingMap b
    let c := g ((incoming949Chart x d n S hn leftCenter).projection z)
    have h := full_sd x d n S hS hAb anchor hn w pos hR s (j₀) z hz
    have hm := P043RotationIncomingSourceMetric.metric_read x d n S hS hn anchor w leftCenter z hz
    have hb := (congrArg (fun t => calibratedHodge nativeBasis t 1 b) hm).symm.trans h
    have h' := P043RotationHodgePostcompose.selfDual nativeBasis ((gq).tensor () z) 1 (tr) b hb
    refine ⟨c • a,?_,P043CoreCapCylinderPositiveHodge.selfDual_smul _ _ _ h'⟩
    apply ContinuousMultilinearMap.ext
    intro v
    have hl := left_read x d n S hS hAb anchor hn w pos hR D26 (v2) leftCenter leftCenter z hz v
    have hv := twoData_read x d n S hS hAb anchor hn w pos hR s (j₀) z v
    have he := hl.trans (congrArg (fun q : AdjointModel => c • F q) hv)
    k036_done he
  · refine ⟨0,left_zero x d n S hS hAb anchor hn w pos hR D26 (v2) leftCenter z hz,?_⟩
    exact (P039CalibratedHodge.starOperator_actual nativeBasis (V) ((gq).tensor () z) 0).symm.trans
      (map_zero (P039CalibratedHodge.starOperator nativeBasis (V) ((gq).tensor () z)))

theorem left_dual : dual (U) (left₂) := by
  intro i
  cases i
  intro z _
  have hs := left_two_sd x d n S hS hAb anchor hn w pos hR s D26 z
  let a := hs.choose
  have ha := hs.choose_spec
  have hstar := P039CalibratedHodge.starOperator_actual nativeBasis (V) ((gq).tensor () z) a
  refine ⟨a, ha.1, ?_⟩
  have h := hstar.trans ha.2
  k036_done h

def leftTarget : (U).TargetCore :=
  pack (U) (left₀) (left₂) (left_dual x d n S hS hAb anchor hn w pos hR s D26 δ)

theorem leftTarget_read :
    let l := leftTarget x d n S hS hAb anchor hn w pos hR s D26 δ
    l.1 = (left₀) ∧ P043NativeEnergyIntegration.targetTwo (U) l.2 = (left₂) :=
  ⟨pack_zero (U) (left₀) (left₂) (left_dual x d n S hS hAb anchor hn w pos hR s D26 δ),
    pack_two (U) (left₀) (left₂) (left_dual x d n S hS hAb anchor hn w pos hR s D26 δ)⟩

#print axioms left_two_sd
#print axioms left_dual
#print axioms leftTarget
#print axioms leftTarget_read
end Knot036.SelectedOutput
end
