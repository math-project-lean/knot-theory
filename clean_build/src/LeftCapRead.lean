import PartialZero
import ReverseMatched
import SelectedOutput
import NativePack
import CylinderRanks
import AllRanks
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


open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open Geometry.GG02.Incoming809 Geometry.GG26CanonicalFibre
open SourceActualIncomingUnknotCollar001
open P037SameWitness P037OriginalFlat P037NativeCapArrows
open P043RotationIncomingInverseSupport
open P043RotationPhysicalCutoff
open Knot036.Back
variable [NeZero n] (D26 : GG26Data x d S hS hAb anchor)
local notation "F" => initialFrame S hS hAb anchor
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local notation "cL" => capLeft x d n S hS hAb anchor hn w pos hR
variable {r : ℕ} (η : Data (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR) r)
local notation "Y" => ((cL) η D26)
theorem left_read (a b : incomingCapBall) (z : E4)
    (hz : z ∈ (incoming949Chart x d n S hn b).domain) (v : Fin r → E4) :
    ((Y) a).val () z v =
      g ((incoming949Chart x d n S hn b).projection z) • F (η.value (.inr (.inl b)) z v) := by
  have ha : z∈(incoming949Chart x d n S hn a).domain := by
    change z∈(incoming863InverseChart a).source
    change z∈(incoming863InverseChart b).source at hz
    rw [(incoming949_chart_exact a).1]
    rw [(incoming949_chart_exact b).1] at hz
    exact hz
  let A := incomingArrow x d n hn S w.Q.D7.charts.beta a b
  have hA : z∈A.base.source := ⟨ha,hz⟩
  have hCov := η.covariant A z hA v
  have hBase := incomingArrow_value x d n hn S w.Q.D7.charts.beta a b z
  have hDerivative := incomingArrow_derivative x d n hn S w.Q.D7.charts.beta a b z
  have hVector : (fun j : Fin r => fderiv ℝ A.base z (v j)) = v := by
    funext j
    exact congrArg (fun L : E4 →L[ℝ] E4 => L (v j)) hDerivative
  have hLeft := congrArg₂ (fun (p : E4) (q : Fin r → E4) =>
    η.value (.inr (.inl b)) p q) hBase hVector
  have hCoefficient : (QF).E A z =
      P026FullModelPieces.capAction (x:=x) (d:=d) (n:=n) (S:=S) anchor (A.incoming.index z) :=
    (P).D29.ordinary.caps_prescribed.1 A z
  have hIndex := incomingArrow_index_zero x d n hn S w.Q.D7.charts.beta a b z hA
  have hActionAtIndex := congrArg (fun k : ZMod n =>
    P026FullModelPieces.capAction (x:=x) (d:=d) (n:=n) (S:=S) anchor k) hIndex
  have hAction := hCoefficient.trans (hActionAtIndex.trans
    (P026FullModelPieces.capAction_zero (x:=x) (d:=d) (n:=n) (S:=S) anchor))
  have hRight := congrArg (fun E : AdjointModel ≃ₗᵢ[ℝ] AdjointModel =>
    E (η.value (.inr (.inl a)) z v)) hAction
  have hc : η.value (.inr (.inl b)) z v =
      η.value (.inr (.inl a)) z v := hLeft.symm.trans (hCov.trans hRight)
  have hProjectionNative := A.projection z hA
  have hProjectionBase := congrArg (fun p : E4 =>
    (normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl b))).projection p) hBase
  have hproj : (incoming949Chart x d n S hn b).projection z =
      (incoming949Chart x d n S hn a).projection z :=
    hProjectionBase.symm.trans hProjectionNative
  have hValueOn := P043RotationIncomingCompactInverse.value_on n x d S hS hAb anchor hn w.Q.D7.charts.beta
    (QF) η a g z ha v
  have hProjectionAndValue := congrArg₂ (fun c q => c • q)
    (congrArg g hproj.symm) (congrArg (F) hc.symm)
  exact hValueOn.trans hProjectionAndValue

theorem left_zero (a : incomingCapBall) (z : E4)
    (hz : z ∉ (incoming949Chart x d n S hn a).domain) :
    ((Y) a).val () z = 0 := by
  have h : z ∉ supportSet x d n S hn anchor w.B :=
    fun hs => hz (supportSet_domain x d n S hn anchor w.B a hs)
  k036_done P043RotationIncomingCompactInverse.value_zero n x d S hS hAb anchor hn w.Q.D7.charts.beta
    (QF) η a g (supportSet x d n S hn anchor w.B)
    (cutoff_zero x d n S hn anchor w.B a) z h

def leftCenter : incomingCapBall := ⟨0,by simp [incomingCapBall, Metric.mem_ball, dist_zero_right]⟩

#print axioms left_read
#print axioms left_zero
#print axioms leftCenter
end Knot036.SelectedOutput
end