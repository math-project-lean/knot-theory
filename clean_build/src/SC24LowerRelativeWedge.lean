import SC24NativeLowerWedge

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Manifold CategoryTheory
open scoped ContDiff Manifold Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC22 SC22R1
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold GC01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem filledLowerWedge_trace_zero (l : LowerSplit) (a : SC01.Erel x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right) :
    SC01.tangentialTrace x d n hn l.degree (filledLowerWedge x d n hn l a.val b) = 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  change SC01.nativeSmoothPullback (𝓡∂4) (𝓘(ℝ,Fin 3 → ℝ))
    (actualBoundary_inclusion_smooth x d n hn) l.degree
      (nativeLowerWedge (𝓡∂4) l a.val b) = 0
  rw [nativePullback_lowerWedge]
  have ha : SC01.nativeSmoothPullback (𝓡∂4) (𝓘(ℝ,Fin 3 → ℝ))
      (actualBoundary_inclusion_smooth x d n hn) l.left a.val = 0 := a.property
  rw [ha]
  apply Subtype.ext
  funext y
  rw [nativeLowerWedge_apply]
  exact lowerWedge_zero_left l _

def relativeLowerWedge (l : LowerSplit) (a : SC01.Erel x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right) : SC01.Erel x d n hn l.degree :=
  ⟨filledLowerWedge x d n hn l a.val b,filledLowerWedge_trace_zero x d n hn l a b⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
