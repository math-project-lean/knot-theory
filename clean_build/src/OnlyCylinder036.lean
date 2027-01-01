import AxisLC036
import EntryGate036
import ExitGate036

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12500
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 5400000
set_option linter.unusedSectionVars false
open Set Function Manifold
set_option linter.style.haveILetI false
open scoped Topology Manifold ContDiff
namespace Knot036.Tail
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativePositiveWeights P037OriginalFlat P037ActualNative P037NativeAtlas P043N01
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingShort P037Postings
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingUnknotCollar001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open Knot036.Neck P037SameWitness
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)


def CylinderTests : Prop :=
  SourceEndpointContracts.Task0306.Input →
  ∀ (x : TargetSpectralPoint) (m : ℕ), 3 ≤ m+1 →
    (∃ ell : ℕ, ((m+1 : ℕ):ℝ) * x.omega.val = (ell:ℝ)) →
    ∀ (d : SourceWorkingDisk x) (S : ASDSetup.Raw.{u} d.disk (m+1) x.omega)
      (hS : S.GeometryConditions) (hp : PositiveNormalConvention S)
      (hAb : EndpointIndexContracts.AbelianBoundary S)
      (B : GG41OriginalSelection x d (m+1) S (Nat.succ_pos m) 1),
       entry_gate x d (m+1) (Nat.succ_pos m) S hS 1 B hAb hp ∧
       exit_gate x d m S hS 1 B hAb hp

#print axioms CylinderTests
end Knot036.Tail
end
