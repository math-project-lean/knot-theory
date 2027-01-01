import P043TargetCapIncomingDual
import P043TargetCapOutgoingTensor

set_option linter.unusedSectionVars false
/-! Preserved helper module: P043RotationOutgoingTargetSource. -/
section P043N04CapTargetAssemblyPart4


/-! Every ordered rank of an actual outgoing signed core is read in the
unchanged original normalized cap coordinates and D29 coefficient family.
This is the common source of rank-zero and genuine rank-two target fields. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingTargetSource
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open Geometry.GG26CanonicalFibre GG28Construction P026FullBundle P026FullFamilyGroupoid
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037OriginalSourceSections P037PairedNative P037ActualNative
open P043RotationNativeCoordinates P043RotationNativeLocalField P043RotationOutgoingCapSource
open P043RotationOutgoingTensorSource

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : TopologicalSpace
    (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "base" => outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
local notation "Fibre" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup Fibre := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ Fibre := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "frame" => initialFrame S hS hAb anchor
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS

def two (s : CapCore x d n S hS hAb anchor hn w 2)
    (q : actual962FullPiece x d n) (z : E4) : E4 [⋀^Fin 2]→L[ℝ]AdjointModel :=
  P043AlternatingTwoProjection.continuousLinear (ordered x d n S hS hAb anchor hn w s q z)

theorem two_smooth (s : CapCore x d n S hS hAb anchor hn w 2)
    (q : actual962FullPiece x d n) :
    ContDiffOn ℝ ∞ (two x d n S hS hAb anchor hn w s q)
      (outgoing809NormalizedChart x d n S hn q).domain :=
  (P043AlternatingTwoProjection.continuousLinear (E:=E4) (V:=AdjointModel)).contDiff.comp_contDiffOn
    (ordered_smooth x d n S hS hAb anchor hn w s q)

theorem two_covariant (s : CapCore x d n S hS hAb anchor hn w 2)
    (hs : CapSigned x d n S hS hAb anchor hn w D26 s)
    (q t : actual962FullPiece x d n)
    (A : Arrow x d n S hn w.Q.D7.charts.beta (Sum.inl q) (Sum.inl t))
    (z : E4) (hz : z∈A.base.source) (v : Fin 2→E4) :
    two x d n S hS hAb anchor hn w s t (A.base z) (fun j=>fderiv ℝ A.base z (v j)) =
      (QF).E A z (two x d n S hS hAb anchor hn w s q z v) := by
  exact P043AlternatingTwoProjection.natural _ _ (fderiv ℝ A.base z)
    ((QF).E A z).toContinuousLinearEquiv.toContinuousLinearMap
    (ordered_covariant x d n S hS hAb anchor hn w pos hR D26 s hs q t A z hz) v

def IsAlternating (s : CapCore x d n S hS hAb anchor hn w 2) : Prop :=
  letI := CS
  P043RotationNativeAlternation.IsAlternating x d S hS hAb anchor (𝓡 4) C cover s

/-- The actual full ordered two-slot readback is unchanged on genuine
alternating input; antisymmetrization introduces no replacement target. -/
theorem two_all_slots (s : CapCore x d n S hS hAb anchor hn w 2)
    (hAlt : IsAlternating x d n S hS hAb anchor hn w s)
    (q : actual962FullPiece x d n) (z : E4) (v : Fin 2→E4) :
    two x d n S hS hAb anchor hn w s q z v = ordered x d n S hS hAb anchor hn w s q z v := by
  letI := CS
  let T : E4 [⋀^Fin 2]→L[ℝ]AdjointModel := {
    toContinuousMultilinearMap := ordered x d n S hS hAb anchor hn w s q z
    map_eq_zero_of_eq' := by
      intro a j k hajk hjk
      change P043RotationOutgoingTensorSource.ordered x d n S hS hAb anchor hn w s q z a = 0
      rw [P043RotationOutgoingTensorSource.ordered_apply x d n S hS hAb anchor hn w s q z a]
      rw [P043RotationNativeAlternation.localField_zero x d S hS hAb anchor
        (𝓡 4) C cover s hAlt (param q) z a j k hajk hjk]
      exact map_zero _ }
  have h := P043AlternatingTwoProjection.project_alternating T
  exact congrArg (fun U : E4 [⋀^Fin 2]→L[ℝ]AdjointModel=>U v) h

/-- Genuine scalar and alternating-two original SOURCE fields on the same
coefficient family. The zero one-field is the unused source component. -/
def sourceSection
    (s0 : CapCore x d n S hS hAb anchor hn w 0)
    (s2 : CapCore x d n S hS hAb anchor hn w 2)
    (hs0 : CapSigned x d n S hS hAb anchor hn w D26 s0)
    (hs2 : CapSigned x d n S hS hAb anchor hn w D26 s2) :
    SourceSection x d n S hn w.Q.D7.charts.beta QF (actual962FullPiece x d n) Sum.inl where
  scalar := scalar x d n S hS hAb anchor hn w s0
  one := fun _ _=>0
  two := two x d n S hS hAb anchor hn w s2
  scalar_compatible := scalar_covariant x d n S hS hAb anchor hn w pos hR D26 s0 hs0
  one_compatible := by intro q r A z hz v; exact (map_zero _).symm
  two_compatible := two_covariant x d n S hS hAb anchor hn w pos hR D26 s2 hs2

#print axioms two_all_slots
#print axioms sourceSection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingTargetSource
end

end P043N04CapTargetAssemblyPart4
