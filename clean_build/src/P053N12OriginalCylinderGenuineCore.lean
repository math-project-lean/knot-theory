import P053N12OriginalCylinderHodge
import P053N12NativeLowDegreeCore
set_option linter.unusedSectionVars false
set_option quotPrecheck false

/-! Exact algebraic source and genuine target core identifications for
the two original physical I13 cylinders. Every map is built from the
actual geometry and coefficient transports. Completion, physical norm,
weight and distribution identities remain separate obligations. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalCylinderGenuineCore
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product
open P037NativeAtlas P037OriginalFlat P037ActualNative P037ProductCalibration
open NativeFiniteJets NativeTargetJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) [NeZero n]
  (hAb : AbelianBoundary S) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)
local notation "V" => InitialFibre x d S hS hAb anchor

namespace Incoming
local notation "Cs" => P043IncomingCylinderAtlas.charts n
local notation "F" => incomingCylinderFiniteDiffeomorph n
local notation "D" => P043IncomingCylinderAtlas.coverData n x d G.gamma G.gamma_pos G.gamma_lt_width.le
local notation "C" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor G D26 delta mu
local notation "Ra" q => P043LocalQuotientCoefficients.alternating x d S hS hAb anchor D26
  SphereTimeModel Cs F D q
local notation "Raw" q => P053E29Cap.Core x d S hS hAb anchor D26 hn G .incomingCylinder q
local notation "Hraw" => P053E29Cap.originalHodgeTwo x d S hS hAb anchor hn G .incomingCylinder
local notation "RawTarget" => P053E29Cap.GenuineCore x d S hS hAb anchor D26 hn G .incomingCylinder Hraw

def sourceEquivalence : (Raw 1) ≃ₗ[ℝ] (C).SourceCore := by
  letI : ∀ i : (C).atlas.Chart, FiniteDimensional ℝ ((C).colour i) :=
    (C).adjoint.finiteDimensional
  exact (P053N12OriginalCylinderCoreEquiv.Incoming.equivalence x d n hn S hS hAb anchor G D26 1).trans
    (P053.N12NativeLowDegreeCore.equivalence (C).atlas (C).colour (C).adjoint 1
      ((C).ordered 1) (Ra 1) (by omega)).symm

def scalarEquivalence : (Raw 0) ≃ₗ[ℝ] ActualNativeCores.Scalar
    (C).atlas (C).colour (C).adjoint ((C).ordered 0) := by
  letI : ∀ i : (C).atlas.Chart, FiniteDimensional ℝ ((C).colour i) :=
    (C).adjoint.finiteDimensional
  exact (P053N12OriginalCylinderCoreEquiv.Incoming.equivalence x d n hn S hS hAb anchor G D26 0).trans
    (P053.N12NativeLowDegreeCore.equivalence (C).atlas (C).colour (C).adjoint 0
      ((C).ordered 0) (Ra 0) (by omega)).symm

def targetEquivalence : RawTarget ≃ₗ[ℝ] (C).TargetCore :=
  (scalarEquivalence x d n hn S hS hAb anchor G D26 delta mu).prodCongr
    (P053N12OriginalCylinderHodge.Incoming.equivalence x d n hn S hS hAb anchor G D26 delta mu)

theorem source_inverse_forward (a : Raw 1) :
    (sourceEquivalence x d n hn S hS hAb anchor G D26 delta mu).symm
      (sourceEquivalence x d n hn S hS hAb anchor G D26 delta mu a) = a :=
  (sourceEquivalence x d n hn S hS hAb anchor G D26 delta mu).symm_apply_apply a

theorem target_inverse_forward (a : RawTarget) :
    (targetEquivalence x d n hn S hS hAb anchor G D26 delta mu).symm
      (targetEquivalence x d n hn S hS hAb anchor G D26 delta mu a) = a :=
  (targetEquivalence x d n hn S hS hAb anchor G D26 delta mu).symm_apply_apply a

#print axioms sourceEquivalence
#print axioms targetEquivalence
#print axioms source_inverse_forward
#print axioms target_inverse_forward
end Incoming

namespace Outgoing
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "Cs" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "F" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "D" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor G
local notation "C" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor G D26 delta mu
local notation "Ra" q => P043LocalQuotientCoefficients.alternating x d S hS hAb anchor D26
  OutgoingNativeProductModel Cs F D q
local notation "Raw" q => P053E29Cap.Core x d S hS hAb anchor D26 hn G .outgoingCylinder q
local notation "Hraw" => P053E29Cap.originalHodgeTwo x d S hS hAb anchor hn G .outgoingCylinder
local notation "RawTarget" => P053E29Cap.GenuineCore x d S hS hAb anchor D26 hn G .outgoingCylinder Hraw

def sourceEquivalence : (Raw 1) ≃ₗ[ℝ] (C).SourceCore := by
  letI : ∀ i : (C).atlas.Chart, FiniteDimensional ℝ ((C).colour i) :=
    (C).adjoint.finiteDimensional
  exact (P053N12OriginalCylinderCoreEquiv.Outgoing.equivalence x d n hn S hS hAb anchor G D26 1).trans
    (P053.N12NativeLowDegreeCore.equivalence (C).atlas (C).colour (C).adjoint 1
      ((C).ordered 1) (Ra 1) (by omega)).symm

def scalarEquivalence : (Raw 0) ≃ₗ[ℝ] ActualNativeCores.Scalar
    (C).atlas (C).colour (C).adjoint ((C).ordered 0) := by
  letI : ∀ i : (C).atlas.Chart, FiniteDimensional ℝ ((C).colour i) :=
    (C).adjoint.finiteDimensional
  exact (P053N12OriginalCylinderCoreEquiv.Outgoing.equivalence x d n hn S hS hAb anchor G D26 0).trans
    (P053.N12NativeLowDegreeCore.equivalence (C).atlas (C).colour (C).adjoint 0
      ((C).ordered 0) (Ra 0) (by omega)).symm

def targetEquivalence : RawTarget ≃ₗ[ℝ] (C).TargetCore :=
  (scalarEquivalence x d n hn S hS hAb anchor G D26 delta mu).prodCongr
    (P053N12OriginalCylinderHodge.Outgoing.equivalence x d n hn S hS hAb anchor G D26 delta mu)

theorem source_inverse_forward (a : Raw 1) :
    (sourceEquivalence x d n hn S hS hAb anchor G D26 delta mu).symm
      (sourceEquivalence x d n hn S hS hAb anchor G D26 delta mu a) = a :=
  (sourceEquivalence x d n hn S hS hAb anchor G D26 delta mu).symm_apply_apply a

theorem target_inverse_forward (a : RawTarget) :
    (targetEquivalence x d n hn S hS hAb anchor G D26 delta mu).symm
      (targetEquivalence x d n hn S hS hAb anchor G D26 delta mu a) = a :=
  (targetEquivalence x d n hn S hS hAb anchor G D26 delta mu).symm_apply_apply a

#print axioms sourceEquivalence
#print axioms targetEquivalence
#print axioms source_inverse_forward
#print axioms target_inverse_forward
end Outgoing

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalCylinderGenuineCore
