import SC25CubeSupportGeometry
import SC25CenteredCubeCoordinates

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace

theorem centeredCube_affineCenter (c : E4) (r : ℝ) :
    affineCubeCenter (centeredCubeOrigin c r) (2*r) = c := by
  ext i
  change (c i-r) + (2*r/2)*1 = c i
  ring

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem centeredChartCube_interior (p : SC01.Filled x d n) (c : E4) (r : ℝ) (hr : 0 < r)
    (ht : letI := capFilledChartedSpace x d n hn
      coordinateBox (centeredCubeLower c r) (centeredCubeUpper c r) ⊆
        (extChartAt (𝓡∂4) p).target)
    (hb : chartBox x d n hn p (centeredCubeLower c r) (centeredCubeUpper c r) ⊆
      (GC01.actualBoundary x d n hn)ᶜ) (y : E4) :
    chartCubeMap x d n hn p (centeredCubeOrigin c r) ((2*r) • coordinatesToE4)
      (centeredChartCube_mapsTo x d n hn p c r hr ht) y ∉ GC01.actualBoundary x d n hn := by
  letI := capFilledChartedSpace x d n hn
  apply hb
  refine ⟨centeredCubeOrigin c r + (2*r) • coordinatesToE4 (centeredUnitClamp y),?_,rfl⟩
  rw [← centeredCube_image c r hr]
  exact ⟨centeredUnitClamp y,unitClamp_mem 4 _,rfl⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
