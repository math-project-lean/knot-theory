import K036OutgoingMixed
import SelectedFull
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
local notation "sel" => sectionOut x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29 (HH) s
local notation "outF" => full x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29 (HH) s
local notation "norm0" => data0 x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29 (HH) s w.Q.g w.Q.D5
local notation "norm2" => data2 x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29 (HH) s w.Q.g w.Q.D5

theorem select_sd (i : w.Q.D7.native.Chart) (z : E4) (hz : z ∈ w.Q.D7.native.domain i) :
    calibratedHodge nativeBasis (sourceTensor x d n S hn anchor w hS (w.Q.D7.charts.finite.index i) z)
      1 ((sel).two i z) = (sel).two i z := by
  have hg := P043RotationSelectedTarget.selected_metric x d n S hS anchor hn w i z
  have h := P037OriginalNativeHodge.actual_selected_star x d n S hS hn hAb anchor w.Q i z
    (s.2.val.val i z)
  have hstar := h.symm.trans (s.2.property i z hz)
  have he := P043RotationHodgePostcompose.selfDual nativeBasis (w.Q.D8.metric.tensor i z) 1
    (e i).toContinuousLinearEquiv.toContinuousLinearMap (s.2.val.val i z) hstar
  k036_done (congrArg (fun g : E4 →L[ℝ] E4 →L[ℝ] ℝ => calibratedHodge nativeBasis g 1 ((sel).two i z)) hg).trans he

theorem full_sd (i : Normalized809Index x d n S) (z : E4)
    (hz : z ∈ (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain) :
    calibratedHodge nativeBasis (sourceTensor x d n S hn anchor w hS i z) 1
      ((outF).two i z) = (outF).two i z := by
  k036_done P043RotationCanonicalSelfDual.canonical x d n S hn anchor w hS (sel)
    (select_sd x d n S hS hAb anchor hn w pos hR s) i z hz

def scalarData : Data (QF) 0 := norm0
def twoData : Data (QF) 2 := norm2

theorem scalarData_read (i : Normalized809Index x d n S) (z : E4) (v : Fin 0 → E4) :
    (scalarData x d n S hS hAb anchor hn w pos hR s).value i z v = (outF).scalar i z := by
  k036_done P043RotationFullOrderedSection.scalar_read (outF)
    (full0_smooth x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29 (HH) s w.Q.g w.Q.D5) i z v

theorem twoData_read (i : Normalized809Index x d n S) (z : E4) (v : Fin 2 → E4) :
    (twoData x d n S hS hAb anchor hn w pos hR s).value i z v = (outF).two i z v := by
  k036_done P043RotationFullOrderedSection.two_read (outF)
    (full2_smooth x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29 (HH) s w.Q.g w.Q.D5) i z v

#print axioms select_sd
#print axioms full_sd
#print axioms scalarData_read
#print axioms twoData_read
end Knot036.SelectedOutput
end
