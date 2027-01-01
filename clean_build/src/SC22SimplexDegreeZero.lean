import SC22SimplexIntegral

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold Convexity CategoryTheory MeasureTheory
open scoped ContDiff Manifold Simplicial Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

theorem coefficientIntegral_degreeZero
    (a : IF01.Coordinates 0 → (IF01.Coordinates 0) [⋀^Fin 0]→L[ℝ] ℂ) :
    coefficientIntegral 0 a = a 0 (fun i => Fin.elim0 i) := by
  unfold coefficientIntegral
  rw [affine_simplex_zero, setIntegral_univ, Measure.volume_pi_eq_dirac 0, integral_dirac]
  congr 1
  funext i
  exact Fin.elim0 i

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem simplexIntegral_degreeZero
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋0⦌))
    (hs : letI := capFilledChartedSpace x d n hn;
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋0⦌) s)
    (omega : SC01.OmegaF x d n hn 0) :
    simplexIntegral x d n hn 0 s hs omega =
      omega.val ((TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋0⦌) s)
        (affineSimplexPoint 0 0 (by rw [affine_simplex_zero]; trivial)))
          (fun i => Fin.elim0 i) := by
  let := capFilledChartedSpace x d n hn
  have hz : (0 : IF01.Coordinates 0) ∈ IF01.coordinateSimplex 0 := by
    rw [affine_simplex_zero]
    trivial
  obtain ⟨p,U,hU,hzU,f,hf,hsrc,hread⟩ :=
    actual_local_affine_extension x d n hn 0 s hs 0 hz
  have hf' : ContDiffOn ℝ ∞ f U := fun y hy => (hf y hy).contDiffWithinAt
  unfold simplexIntegral
  rw [coefficientIntegral_degreeZero,
    simplexCoefficient_readback x d n hn 0 0 s hs omega p U hU f hf' hsrc hread 0 hz hzU]
  simp only [SC01.nativeCoordinate, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  trans omega.val ((extChartAt (𝓡∂4) p).symm (f 0)) (fun i => Fin.elim0 i)
  · congr 1
    funext i
    exact Fin.elim0 i
  · apply congrArg (fun q : SC01.Filled x d n => omega.val q (fun i => Fin.elim0 i))
    rw [hread 0 hz hzU]
    exact (extChartAt (𝓡∂4) p).left_inv (hsrc 0 hz hzU)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
