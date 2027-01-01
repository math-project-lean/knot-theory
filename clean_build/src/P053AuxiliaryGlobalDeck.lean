import P053E29AuxiliaryGeometry

/-! The literal original global deck action on each auxiliary carrier. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open scoped Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
open Geometry Geometry.GG41Original P037OriginalFlat P037ActualNative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle) (hn : 0 < n)
  (G : GG41OriginalSelection x d n S hn anchor)

def auxiliaryGlobalDeck (part : AuxiliaryComponent) (k : ZMod n) :
    Carrier x d hn part → Carrier x d hn part := by
  cases part with
  | outgoingCap =>
      letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor G
      exact fun p => outgoingCapFiniteDiffeomorph x d S hS anchor hn G k p
  | incomingCap =>
      letI := P037IncomingShort.chartedSpace x d G.gamma G.gamma_pos G.gamma_lt_width.le
      exact fun p => P037IncomingGeometry.shortFiniteDiffeomorph
        x d G.gamma G.gamma_pos G.gamma_lt_width.le n k p
  | outgoingCylinder =>
      letI := outgoingBoundaryChartedSpace x d n hn
      exact fun p => outgoingCylinderFiniteDiffeomorph x d n hn k p
  | incomingCylinder =>
      exact fun p => incomingCylinderFiniteDiffeomorph n k p

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap.auxiliaryGlobalDeck
