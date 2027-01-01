import P026GG28CapGlobalOutgoing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026FullBundle
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
/-- A true smooth arrow with smooth inverse on the literal two full charts. -/
structure SmoothNativeArrow {Y : Type u} [TopologicalSpace Y]
    (C D : Registry809.Native949ChartData Y) extends P026GG28CapGlobalOutgoing.NativeArrow C D where
  smooth_inverse : ContDiffOn ℝ ∞ base.symm base.target

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026FullBundle
