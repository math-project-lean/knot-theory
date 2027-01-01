import P043CapOutgoingFieldRead
import P043SourceLocalInversePhysicalEndsAssembly

/-! Exact preserved original physical-end section; every remaining section is mandatory in the final aggregator. -/

section P043SourceLocalInverseAssemblyPart2
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

section SourceAssemblyPart7

/-! The literal incoming normalized cap parameter is the inverse of the
preserved radial diffeomorphism on its full chart domain. Both the point
and every genuine tangent slot are identified, including the branch axis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingCapParameter
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
  (incoming949_chart_exact)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Incoming809 P037IncomingGeometry P037IncomingAuxiliary
open P043RotationNativeCoordinates P043RotationNativeLocalField P037OriginalFlat
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (gamma : ℝ) (hgamma : 0<gamma) (hwidth : gamma≤capAttachmentWidth x d)
local notation "CS" => P037IncomingShort.chartedSpace x d gamma hgamma hwidth
local notation "L" => radialDiffeomorph x d gamma hgamma hwidth

p043_incoming_canonical_observe "physical_ends_033"
def inverseChart (a : incomingCapBall) : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 incomingCapBall ∞ where
  toPartialEquiv := (incoming863InverseChart a).toPartialEquiv
  open_source := (incoming863InverseChart a).open_source
  open_target := (incoming863InverseChart a).open_target
  contMDiffOn_toFun := (incoming863_inverse_chart_smooth a).1
  contMDiffOn_invFun := (incoming863_inverse_chart_smooth a).2

p043_incoming_canonical_observe "physical_ends_034"
def parameter (a : incomingCapBall) :
    letI := CS; PartialDiffeomorph (𝓡 4) (𝓡 4) E4 (ActualIncomingNativeCap x d) ∞ := by
  letI := CS
  exact (inverseChart a).trans (P037IncomingGeometry.shortCapPosting x d gamma hgamma hwidth)

p043_incoming_canonical_observe "physical_ends_035"
theorem parameter_source (a : incomingCapBall) :
    letI := CS; (parameter x d gamma hgamma hwidth a).source=(incoming863InverseChart a).source := by
  letI := CS
  ext z
  change (z∈(incoming863InverseChart a).source ∧
    incoming863InverseChart a z∈(P037IncomingGeometry.shortCapPosting x d gamma hgamma hwidth).source) ↔ _
  rw [P037IncomingGeometry.shortCapPosting_source]
  simp only [mem_univ,and_true]

p043_incoming_canonical_observe "physical_ends_036"
theorem radial_parameter (a : incomingCapBall) (z : E4)
    (hz : z∈(incoming863InverseChart a).source) :
    letI := CS; L (parameter x d gamma hgamma hwidth a z)=z := by
  letI := CS
  change L (capPoint x d (incoming863InverseChart a z))=z
  rw [radialDiffeomorph_cap]
  exact (incoming949_chart_exact a).2.2 z hz

p043_incoming_canonical_observe "physical_ends_037"
theorem parameter_eq_radial_inverse (a : incomingCapBall) (z : E4)
    (hz : z∈(incoming863InverseChart a).source) :
    letI := CS; parameter x d gamma hgamma hwidth a z=(L).symm z := by
  letI := CS
  apply (L).injective
  exact (radial_parameter x d gamma hgamma hwidth a z hz).trans ((L).apply_symm_apply z).symm

p043_incoming_canonical_observe "physical_ends_038"
theorem parameter_derivative (a : incomingCapBall) (z : E4)
    (hz : z∈(incoming863InverseChart a).source) :
    letI := CS
    mfderiv (𝓡 4) (𝓡 4) (parameter x d gamma hgamma hwidth a) z=
      mfderiv (𝓡 4) (𝓡 4) (L).symm z := by
  letI := CS
  have he : (parameter x d gamma hgamma hwidth a : E4→ActualIncomingNativeCap x d)=ᶠ[𝓝 z](L).symm := by
    filter_upwards [(incoming863InverseChart a).open_source.mem_nhds hz] with y hy
    exact parameter_eq_radial_inverse x d gamma hgamma hwidth a y hy
  exact he.mfderiv_eq

universe u
variable {n : ℕ} [NeZero n] (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {ι : Type} (C : letI := P037IncomingShort.chartedSpace x d gamma hgamma hwidth; ι→PartialDiffeomorph (𝓡 4) (𝓡 4)
    (ActualIncomingNativeCap x d) E4 ∞)
  (covers : letI := P037IncomingShort.chartedSpace x d gamma hgamma hwidth; ∀p : ActualIncomingNativeCap x d,∃i,p∈(C i).source)
  {r : ℕ} (s : letI := P037IncomingShort.chartedSpace x d gamma hgamma hwidth; OrderedCore x d S hS hAb anchor (𝓡 4) C covers r)

p043_incoming_canonical_observe "physical_ends_039"
theorem localField_eq_globalField (a : incomingCapBall) (z : E4)
    (hz : z∈(incoming863InverseChart a).source) :
    letI := CS
    localField x d S hS hAb anchor (𝓡 4) C covers s (parameter x d gamma hgamma hwidth a) z=
      globalField x d S hS hAb anchor (𝓡 4) C covers s L z := by
  letI := CS
  unfold localField globalField
  rw [parameter_eq_radial_inverse x d gamma hgamma hwidth a z hz,
    parameter_derivative x d gamma hgamma hwidth a z hz]

#print axioms radial_parameter
#print axioms parameter_derivative
#print axioms localField_eq_globalField
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingCapParameter

end
end SourceAssemblyPart7

end P043SourceLocalInverseAssemblyPart2
