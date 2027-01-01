import SC25ChartCubeMap

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
open Set Manifold CategoryTheory
open scoped ContDiff Manifold Simplicial Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SC22R1 SC20Actual

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The constructed chart chain is literally the image of the retained
PD04 integer cube under the displayed continuous chart map. -/
theorem chartCubeIntegerChain_push (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target) :
    chartCubeIntegerChain x d n hn p b L hm =
      ((integralSingularChainMap (chartCubeMap x d n hn p b L hm)).f 4).hom
        (ExceptionalPairing.cubeChain 4 PD04.fourOriginal) := by
  unfold chartCubeIntegerChain ExceptionalPairing.cubeChain
  simp only [map_sum, map_zsmul, Equiv.symm_apply_apply, integralSimplexChain_map]
  apply Finset.sum_congr rfl
  intro π _
  apply congrArg (fun s => (π.sign : ℤ) • integralSimplexChain 4 s)
  apply (integralSingularSimplexEquiv 4 (SC01.Filled x d n)).injective
  rw [chartCubeSimplex_readback, integralSingularSimplexMap_apply, Equiv.apply_symm_apply]

/-- The original SC20/AD06 coefficient and quotient maps read the exact
same physical integer cube after its chart push. -/
theorem chartCubeChain_original_push (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target) :
    ((AD06.relativeMap x d n hn).f 4).hom (chartCubeChain x d n hn p b L hm) =
      (((TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff).f 4).hom
        (originalQChain 4
          (((integralSingularChainMap (chartCubeMap x d n hn p b L hm)).f 4).hom
            (ExceptionalPairing.cubeChain 4 PD04.fourOriginal))) := by
  rw [chartCubeChain_ordinary, chartCubeIntegerChain_push]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
