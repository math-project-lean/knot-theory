import SC24NativeTopWedge

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Manifold
open scoped Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC01 SC22Deck
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem conjugateFilled_closed (k : ℕ) (a : OmegaF x d n hn k)
    (ha : dFilled x d n hn k a = 0) :
    dFilled x d n hn k (conjugateFilled x d n hn k a) = 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  change nativeD (𝓡∂4) k (SC10.smoothFirstConj (𝓡∂4) k a) = 0
  rw [SC10.nativeD_smoothFirstConj]
  change SC10.smoothFirstConj (𝓡∂4) (k+1) (dFilled x d n hn k a) = 0
  rw [ha]
  exact conjugateNative_zero (𝓡∂4) (k+1)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
