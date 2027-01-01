import P043RotationSelectedTargetBase

/-! Actual same-Q selected scalar and genuine self-dual two-form cores.
The alternating projection is the identity on every source two-form; the
metric and Hodge are the original N11 compact channel's literal fields. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections P043RotationFullOrderedSection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open ASDNormalConventions ASDCharacteristicNumbers P026OriginalContext
open P030ExactHodge P037Hodge P037BandFields P037PairedSourceMetric
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
attribute [local instance] selectedTargetAttachmentTopology
attribute [local instance] selectedTargetAttachmentCompactSpace
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7


variable (s : SourceSection x d n S hn w.Q.D7.charts.beta
    (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)
    (Normalized809Index x d n S) id)
variable (h0 : ∀i,ContDiffOn ℝ ∞ (s.scalar i)
    (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (h2 : ∀i,ContDiffOn ℝ ∞ (s.two i)
    (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)

abbrev TargetCore := ActualNativeCores.Target w.Q.D7.native F (P).D28.native
  ((P).D29.tensor.alternating 2) (originalSelectedHodge x d n S hS hAb anchor hn w.Q)
  ((P).D29.tensor.ordered 0)

set_option maxHeartbeats 1000000 in
set_option diagnostics false in
def core
    (hsd : ∀i z,z∈(normalized809Family x d n S hn w.Q.D7.charts.beta i).domain→
      calibratedHodge nativeBasis (sourceTensor x d n S hn anchor w hS i z) 1
        (s.two i z)=s.two i z) : TargetCore x d n S hS hAb anchor hn w pos hR := by
  refine ⟨scalarCore x d n S hS hAb anchor hn w pos hR s h0,
    ⟨alternating x d n S hS hAb anchor hn w pos hR s h2,?_⟩⟩
  intro i z hz
  have hread := two_read x d n S hS hAb anchor hn w pos hR s h2 i z hz
  have hmetric := congrArg
    (fun g : E4 →L[ℝ] E4 →L[ℝ] ℝ =>
      calibratedHodge nativeBasis g 1
        ((e i).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
          (s.two (w.Q.D7.charts.finite.index i) z)))
    (selected_metric x d n S hS anchor hn w i z).symm
  have hselfdual := P043RotationHodgePostcompose.selfDual nativeBasis
    (sourceTensor x d n S hn anchor w hS (w.Q.D7.charts.finite.index i) z) 1
    (e i).symm.toContinuousLinearEquiv.toContinuousLinearMap
    (s.two (w.Q.D7.charts.finite.index i) z)
    (hsd (w.Q.D7.charts.finite.index i) z hz)
  exact (P037OriginalNativeHodge.actual_selected_star x d n S hS hn hAb anchor w.Q i z
    ((alternating x d n S hS hAb anchor hn w pos hR s h2).val i z)).trans
    ((congrArg
      (fun A : E4 [⋀^Fin 2]→L[ℝ] F i =>
        calibratedHodge nativeBasis (w.Q.D8.metric.tensor i z) 1 A)
      hread).trans (hmetric.trans (hselfdual.trans hread.symm)))


#print axioms core
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget
