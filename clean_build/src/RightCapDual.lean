import NativePack
import RightCapRead
import RegularDetection
import DualOnCover
import CylinderHodgeInverse
import AllRanks
import NativeTargetBack
import CanonicalOutput
import GlobalTargetBack
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9600
open Set Function Filter Topology Manifold
open scoped Manifold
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
local notation "F" => initialFrame S hS hAb anchor
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local notation "v2" => twoData x d n S hS hAb anchor hn w pos hR s

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809
open Geometry.GG02.Reentry983 Geometry.GG41Original
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing SourceCapFilledHausdorff
open P037OutgoingOriginalCap P037NativeAtlas P043RotationNativeCoordinates
open P043RotationOutgoingPositiveParameter P037OrientedCharts

local notation "K" => modelWithCornersEuclideanHalfSpace 4
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "pg" => P037OutgoingOriented.nativeMetric x d n hn S anchor w.B hS
local instance : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "fr" => (F).toContinuousLinearEquiv.toContinuousLinearMap
local notation "IX" => actual962FullPiece x d n
local notation "c₀" => outgoing809NormalizedChart x d n S hn
local notation "oldq" => P043RotationOutgoingInverse.oldCore x d n hn S hS hAb anchor w.B
  w.Q.D7.charts.beta (QF)
local notation "applyT" => fun {q t : actual962FullPiece x d n}
    (A : Arrow x d n S hn w.Q.D7.charts.beta (.inl q) (.inl t)) z => (P).D29.ordinary.caps_prescribed.2 A z


local notation "R" => capOld x d n S hS hAb anchor hn w pos hR
local notation "twoQ" => (R) (v2)
local notation "std" => Cover.standard x d S hS hAb anchor (𝓡 4) C cv pg (twoQ)

theorem right_standard_chart (q : IX) (z : E4) (hz : z ∈ (c₀ q).domain) :
    letI := CS
    ∃ i, param q z ∈ (C i).source ∧ (std) i (C i (param q z)) := by
  letI := CS
  have hsB := sign_exists x d n hn S q z
  let b : Bool := hsB.choose
  have hb := hsB.choose_spec
  let i : ((↥(nativeAuxCapInterior x d n) ⊕ (OutgoingChartIndex x d n hn × ℝ)) × Bool) :=
    (Sum.inl (capIndex x d n q), b)
  have hi : param q z ∈ (C i).source :=
    chart_source x d n hn S anchor w hS q b z hz hb
  let T := coordinates x d n hn S q b
  let E := (fr).compContinuousAlternatingMap ((outF).two (.inl q) z)
  let c := g ((c₀ q).projection z)
  let a := c • E.compContinuousLinearMap T.symm.toContinuousLinearMap
  have hs := full_sd x d n S hS hAb anchor hn w pos hR s (.inl q) z hz
  have ht := P043RotationHodgePostcompose.selfDual nativeBasis
    (sourceTensor x d n S hn anchor w hS (.inl q) z) 1 (fr) ((outF).two (.inl q) z) hs
  have hv : C i (param q z) = T z := chart_value x d n hn S anchor w hS q b z hz
  refine ⟨i,hi,a,?_,?_⟩
  · apply ContinuousMultilinearMap.ext
    intro v
    have hp := P043RotationOutgoingCapParameter.parameter_source x d n hn S anchor w.B hS q z hz
    let u : Fin 2 → E4 := fun l => T.symm (v l)
    have hx := P043RotationNativeLocalField.localField_chart x d S hS hAb anchor (𝓡 4)
      C cv (twoQ) (param q) i z ⟨hp,hi⟩ u
    have hd := chart_derivative x d n hn S anchor w hS q b z hz
    have he : (fun j => fderiv ℝ ((param q).trans (C i)) z (u j)) = v := by
      funext j
      exact (congrArg (fun D : E4 →L[ℝ] E4 => D (u j)) hd).trans (T.apply_symm_apply (v j))
    have h₁ := congrArg (fun w' : Fin 2 → E4 => (twoQ).val i (C i (param q z)) w') he.symm
    have hval := capOld_read x d n S hS hAb anchor hn w pos hR (v2) q z hz u
    have h₂ := congrArg (fun A : AdjointModel => c • (F) A)
      (twoData_read x d n S hS hAb anchor hn w pos hR s (.inl q) z u)
    k036_done h₁.trans (hx.symm.trans (hval.trans h₂))
  · have heq := congrArg (fun p : E4 => calibratedHodge nativeBasis ((pg).tensor i p) 1 a) hv
    have h₁ := Global.return_isometry (sourceTensor x d n S hn anchor w hS (.inl q) z)
      ((pg).tensor i (T z)) T (positive x d n hn S q b z hz hb)
      (P043RotationOutgoingPositiveParameter.metric x d n hn S anchor w hS q b z hz) E ht c
    k036_done heq.trans h₁

theorem right_standard (p : N) :
    letI := CS
    ∃ i, p ∈ (C i).source ∧ (std) i (C i p) := by
  letI := CS
  by_cases hp : p ∈ range L
  · have hq := right_cover x d n S hS anchor hn w p hp
    let q : IX := hq.choose
    have hz := hq.choose_spec
    let z : E4 := hz.choose
    have hmem : z ∈ (c₀ q).domain := hz.choose_spec.1
    have he : param q z = p := hz.choose_spec.2
    have hc := right_standard_chart x d n S hS hAb anchor hn w pos hR s q z hmem
    exact Eq.mp (congrArg (fun t : N => ∃ i, t ∈ (C i).source ∧ (std) i (C i t)) he) hc
  · have hc := (cv) p
    let i := hc.choose
    have hi : p ∈ (C i).source := hc.choose_spec
    refine ⟨i,hi,Cover.standard_zero x d S hS hAb anchor (𝓡 4) C cv pg (twoQ) i (C i p) ?_⟩
    apply ContinuousMultilinearMap.ext
    intro v
    let u := fun j : Fin 2 => mfderiv (𝓡 4) (𝓡 4) (C i).symm (C i p) (v j)
    have h := tangent_chart x d S hS hAb anchor (𝓡 4) C cv (twoQ) i (C i p)
      ((C i).map_source hi) v
    exact h.symm.trans ((congrArg (fun t : N => tangent x d S hS hAb anchor (𝓡 4) C cv (twoQ) t u)
      ((C i).left_inv hi)).trans (capOld_zero x d n S hS hAb anchor hn w pos hR (v2) p hp u))

#print axioms right_standard_chart
#print axioms right_standard
end Knot036.SelectedOutput
end
