import P043OutgoingTargetTensorReads

set_option linter.unusedSectionVars false
section P043N04CapTargetAssemblyPart3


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

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingTensorSource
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
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "base" => outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
local notation "V" => InitialFibre x d S hS hAb anchor
attribute [local instance] outT2 outTopo outNormGroup outProduct

local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "frame" => initialFrame S hS hAb anchor
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS

def scalar (s : CapCore x d n S hS hAb anchor hn w 0)
    (q : actual962FullPiece x d n) (z : E4) : AdjointModel :=
  ordered x d n S hS hAb anchor hn w s q z Fin.elim0

theorem scalar_smooth (s : CapCore x d n S hS hAb anchor hn w 0)
    (q : actual962FullPiece x d n) :
    ContDiffOn ℝ ∞ (scalar x d n S hS hAb anchor hn w s q)
      (outgoing809NormalizedChart x d n S hn q).domain := by
  let ev : NativeOrdered 4 0 AdjointModel→L[ℝ]AdjointModel :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0=>E4) AdjointModel Fin.elim0
  change ContDiffOn ℝ ∞ (ev ∘ ordered x d n S hS hAb anchor hn w s q)
    (outgoing809NormalizedChart x d n S hn q).domain
  exact ev.contDiff.comp_contDiffOn (ordered_smooth x d n S hS hAb anchor hn w s q)

theorem scalar_covariant (s : CapCore x d n S hS hAb anchor hn w 0)
    (hs : CapSigned x d n S hS hAb anchor hn w D26 s)
    (q t : actual962FullPiece x d n)
    (A : Arrow x d n S hn w.Q.D7.charts.beta (Sum.inl q) (Sum.inl t))
    (z : E4) (hz : z∈A.base.source) :
    scalar x d n S hS hAb anchor hn w s t (A.base z) =
      (QF).E A z (scalar x d n S hS hAb anchor hn w s q z) := by
  letI := CS
  have h := ordered_covariant (r := 0) x d n S hS hAb anchor hn w pos hR D26
    s hs q t A z hz (Fin.elim0 : Fin 0→E4)
  have he : (fun j : Fin 0 => fderiv ℝ A.base z (Fin.elim0 j)) = Fin.elim0 := Subsingleton.elim _ _
  change ordered x d n S hS hAb anchor hn w s t (A.base z) Fin.elim0 =
    (QF).E A z (ordered x d n S hS hAb anchor hn w s q z Fin.elim0)
  exact (congrArg (fun a : Fin 0→E4 =>
    ordered x d n S hS hAb anchor hn w s t (A.base z) a) he).symm.trans h

#print axioms scalar_covariant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingTensorSource
end

end P043N04CapTargetAssemblyPart3

