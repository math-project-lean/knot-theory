import SC25CubeIntegralOn

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Set MeasureTheory Manifold Convexity CategoryTheory
open scoped ContDiff Manifold Simplicial Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SC22R1 SC20Actual

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The original signed chamber simplex in an actual filled chart. -/
def chartCubeSimplex (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target)
    (π : Equiv.Perm (Fin 4)) :
    (SC22.actualSmoothSingular x d n hn).obj (Opposite.op ⦋4⦌) := by
  letI := capFilledChartedSpace x d n hn
  exact admissibleChartSimplex x d n hn 4 p
    (fun y => b + (L.comp (originalChamberDerivative π)) y)
    (contDiff_const.add (L.comp (originalChamberDerivative π)).contDiff)
    (fun y hy => hm (originalChamber_mem_cube π y hy))

/-- A chain in the unchanged relative admissible complex, retaining the
original permutation signs as rationalizations of the integer signs. -/
def chartCubeChain (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target) :
    (AD06.relativeAdmissible x d n hn).X 4 :=
  ∑ π : Equiv.Perm (Fin 4), SC22.signedRelativeSimplexChain x d n hn 4
    ((π.sign : ℤ) : ℚ) (chartCubeSimplex x d n hn p b L hm π)

def chartCubePullback (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4) (a : SC01.OmegaF x d n hn 4) :
    IF01.Coordinates 4 → (IF01.Coordinates 4) [⋀^Fin 4]→L[ℝ] ℂ :=
  letI := capFilledChartedSpace x d n hn
  fun y => (SC01.nativeCoordinate (𝓡∂4) 4 a.val p (b + L y)).compContinuousLinearMap L

theorem chartCubePullback_continuousOn (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target)
    (a : SC01.OmegaF x d n hn 4) :
    ContinuousOn (fun y => chartCubePullback x d n hn p b L a y (Pi.basisFun ℝ (Fin 4)))
      (Icc 0 1) := by
  letI := capFilledChartedSpace x d n hn
  change ContinuousOn
    (fun y => SC01.nativeCoordinate (𝓡∂4) 4 a.val p (b + L y)
      (fun i => L ((Pi.basisFun ℝ (Fin 4)) i))) (Icc 0 1)
  exact (((a.property p).continuousOn).comp
    (continuous_const.add L.continuous).continuousOn hm).eval_const _

theorem chartCubeSimplex_integral (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target)
    (π : Equiv.Perm (Fin 4)) (a : SC01.OmegaF x d n hn 4) :
    simplexIntegral x d n hn 4 (chartCubeSimplex x d n hn p b L hm π).val
      (chartCubeSimplex x d n hn p b L hm π).property a =
        coefficientIntegral 4
          (originalChamberPullback π (chartCubePullback x d n hn p b L a)) := by
  letI := capFilledChartedSpace x d n hn
  exact actual_affine_simplex_integral x d n hn 4 p b
    (L.comp (originalChamberDerivative π))
    (fun y hy => hm (originalChamber_mem_cube π y hy)) a

/-- The actual SC22 relative integral of the original signed chart cube
equals its literal chart-form integral, with coefficient one. -/
theorem chartCubeChain_integral (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target)
    (a : SC01.Erel x d n hn 4) :
    (SC22.relativeIntegration x d n hn 4 a).hom (chartCubeChain x d n hn p b L hm) =
      ∫ y in Icc 0 1, chartCubePullback x d n hn p b L a.val y
        (Pi.basisFun ℝ (Fin 4)) := by
  unfold chartCubeChain
  rw [map_sum]
  trans ∑ π : Equiv.Perm (Fin 4), (π.sign : ℤ) • coefficientIntegral 4
    (originalChamberPullback π (chartCubePullback x d n hn p b L a.val))
  · apply Finset.sum_congr rfl
    intro π _
    have h := SC22.relativeIntegration_signed_generator x d n hn 4
      ((π.sign : ℤ) : ℚ) a (chartCubeSimplex x d n hn p b L hm π)
    rw [chartCubeSimplex_integral x d n hn p b L hm π a.val] at h
    simpa only [Int.cast_smul_eq_zsmul] using h
  · exact original_cube_integral_on _ (chartCubePullback_continuousOn x d n hn p b L hm a.val)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
