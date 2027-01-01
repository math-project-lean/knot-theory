import P037OutgoingCapDeckOrientation
import P037OutgoingOrientationPropagation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingDeckOrientation
open Geometry Geometry.GG41Original P037OutgoingOrientation
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]

theorem originalCapPositive : CapPositive x d n hn S anchor B hS :=
  P037OutgoingCapDeck.global_cap_chart x d n hn S anchor B hS

def global_chart := P037OutgoingOrientation.global_chart x d n hn S anchor B hS
  (originalCapPositive x d n hn S anchor B hS)

def cylinder_global_chart := P037OutgoingOrientation.cylinder_global_chart x d n hn S anchor B hS
  (originalCapPositive x d n hn S anchor B hS)

#print axioms originalCapPositive
#print axioms global_chart
#print axioms cylinder_global_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingDeckOrientation
