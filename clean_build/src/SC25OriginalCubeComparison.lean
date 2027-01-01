import SC25CanonicalClassIdentification
import SC25OriginalCubeClass

/-! Local signed-cube evaluation for the unchanged original relative
fundamental class, with no orientation-family witness as an input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
open Set CategoryTheory DifferentialGeometry.Topology Manifold
open scoped Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem originalFundamental_centeredCube
    (p : SC01.Filled x d n) (hp : p ∉ GC01.actualBoundary x d n hn) (r : ℝ) (hr : 0 < r) :
    letI := capFilledChartedSpace x d n hn
    let c := extChartAt (𝓡∂4) p p
    ∀ (ht : coordinateBox (centeredCubeLower c r) (centeredCubeUpper c r) ⊆
      (extChartAt (𝓡∂4) p).target)
      (hb : chartBox x d n hn p (centeredCubeLower c r) (centeredCubeUpper c r) ⊆
        (GC01.actualBoundary x d n hn)ᶜ)
      (hBO : GC01.actualBoundary x d n hn ⊆
        (chartBox x d n hn p (centeredCubeLower c (r/2)) (centeredCubeUpper c (r/2)))ᶜ),
    let O := (chartBox x d n hn p (centeredCubeLower c (r/2)) (centeredCubeUpper c (r/2)))ᶜ
    let hm := centeredChartCube_mapsTo x d n hn p c r hr ht
    let hw := centeredChartCube_wall_avoids x d n hn p c r hr ht
    (HomologicalComplex.homologyMap
      (SSetPair.chainComplexMap (ordinaryEnlargeMap x d n hn O hBO) SC20Actual.rationalCoeff) 4).hom
      (rationalFundamental x d n hn) =
    PD06.signInteger (SC09.filledSign x d n p c) •
      (DG01.RationalCap.integerToRationalRelativeH O 4).hom
        (integralRelativeHomologyMap 4
          (chartCubeMap x d n hn p (centeredCubeOrigin c r) ((2*r) • coordinatesToE4) hm)
          hw PD06.wallCubeClass) := by
  letI := capFilledChartedSpace x d n hn
  letI := GC01.actualAuxiliaryDouble_hausdorff x d n hn
  dsimp only
  intro ht hb hBO
  obtain ⟨i,ac,v,full,pos,hOriginal⟩ := exists_original_canonicalComparison x d n hn
  exact originalFundamental_centeredCube_of_canonical x d n hn i ac
    ((PD06.absoluteRestriction (GC01.ActualAuxiliaryDouble x d n hn) 4
      (range (GC01.inclusion (GC01.actualBoundary x d n hn) true))).hom v)
    pos hOriginal p hp r hr ht hb hBO

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
