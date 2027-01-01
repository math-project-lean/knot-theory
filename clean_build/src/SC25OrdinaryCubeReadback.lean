import SC25ChartCubeChain

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Set Manifold Convexity CategoryTheory
open scoped ContDiff Manifold Simplicial Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SC22R1 SC20Actual

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The unchanged AD06 inclusion maps the actual SC22 generator to the
same ordinary rational singular generator, with coefficient one. -/
theorem absoluteSimplexChain_ordinary (k : ℕ)
    (s : (SC22.actualSmoothSingular x d n hn).obj (Opposite.op ⦋k⦌)) :
    ((AD06.absoluteMap x d n hn).f k).hom (SC22.absoluteSimplexChain x d n hn k s) =
      DG01.RationalCap.unitQ k s.val := by
  have h := SSet.ι_chainComplexMap_f _ _
    (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff s
  exact congrArg (fun f => f.hom (ULift.up (1 : ℚ))) h

/-- The literal relative quotient is preserved on the same generator. -/
theorem relativeSimplexChain_ordinary (k : ℕ)
    (s : (SC22.actualSmoothSingular x d n hn).obj (Opposite.op ⦋k⦌)) :
    ((AD06.relativeMap x d n hn).f k).hom (SC22.relativeSimplexChain x d n hn k s) =
      (((TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff).f k).hom
        (DG01.RationalCap.unitQ k s.val) := by
  have h := congrArg (fun f => (f.f k).hom (SC22.absoluteSimplexChain x d n hn k s))
    (AD06.original_quotient x d n hn)
  change (((TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff).f k).hom
      (((AD06.absoluteMap x d n hn).f k).hom (SC22.absoluteSimplexChain x d n hn k s)) = _ at h
  rw [absoluteSimplexChain_ordinary] at h
  exact h.symm

theorem originalQChain_generator (k : ℕ)
    (s : integralSingularSimplex k (SC01.Filled x d n)) :
    originalQChain k (integralSimplexChain k s) = DG01.RationalCap.unitQ k s := by
  rw [SC20946.originalQChain_eq_current]
  exact originalIntegerQDegree_on_simplex k s

/-- An integer chain on the very same chart simplices and the original
PD04 permutation signs. This is a readback of the constructed chain, not
an alternate choice of a fundamental class. -/
def chartCubeIntegerChain (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target) :
    ExceptionalPairing.Chain 4 (SC01.Filled x d n) :=
  ExceptionalPairing.cubeChain 4 (fun π =>
    integralSingularSimplexEquiv 4 (SC01.Filled x d n)
      (chartCubeSimplex x d n hn p b L hm π).val)

/-- AD06's image is exactly the original integer-to-rational chain map
applied to the signed PD04 cube and then the original relative quotient. -/
theorem chartCubeChain_ordinary (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target) :
    ((AD06.relativeMap x d n hn).f 4).hom (chartCubeChain x d n hn p b L hm) =
      (((TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff).f 4).hom
        (originalQChain 4 (chartCubeIntegerChain x d n hn p b L hm)) := by
  unfold chartCubeChain chartCubeIntegerChain ExceptionalPairing.cubeChain
  simp only [map_sum, map_zsmul, Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro π _
  rw [originalQChain_generator]
  change ((AD06.relativeMap x d n hn).f 4).hom
    (((π.sign : ℤ) : ℚ) • SC22.relativeSimplexChain x d n hn 4
      (chartCubeSimplex x d n hn p b L hm π)) = _
  rw [map_smul, relativeSimplexChain_ordinary]
  exact Int.cast_smul_eq_zsmul ℚ (π.sign : ℤ) _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
