import SC25PositiveCube
import SC25TopEvaluation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set MeasureTheory Manifold Convexity CategoryTheory
open scoped ContDiff Manifold Simplicial Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SC22R1

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The actual SC22 glued pullback agrees with any single original chart
extension over the simplex. All inputs here describe the chart and map;
there is no integration or pairing comparison hypothesis. -/
theorem simplexIntegral_single_chart (k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋k⦌))
    (hs : letI := capFilledChartedSpace x d n hn;
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k⦌) s)
    (a : SC01.OmegaF x d n hn k) :
    letI := capFilledChartedSpace x d n hn;
    ∀ (p : SC01.Filled x d n) (U : Set (IF01.Coordinates k)), IsOpen U →
    IF01.coordinateSimplex k ⊆ U →
    ∀ (f : IF01.Coordinates k → E4), ContDiffOn ℝ ∞ f U →
    (∀ y (hy : y ∈ IF01.coordinateSimplex k),
      (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋k⦌) s)
        (affineSimplexPoint k y hy) ∈ (extChartAt (𝓡∂4) p).source) →
    (∀ y (hy : y ∈ IF01.coordinateSimplex k),
      f y = extChartAt (𝓡∂4) p
        ((TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋k⦌) s)
          (affineSimplexPoint k y hy))) →
    simplexIntegral x d n hn k s hs a =
      ∫ y in IF01.coordinateSimplex k,
        ((SC01.nativeCoordinate (𝓡∂4) k a.val p (f y)).compContinuousLinearMap
          (fderiv ℝ f y)) (Pi.basisFun ℝ (Fin k)) := by
  letI := capFilledChartedSpace x d n hn
  intro p U hU hsub f hf hsrc hread
  unfold simplexIntegral coefficientIntegral
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (IF01.coordinateSimplex_isCompact k).isClosed.measurableSet]
    with y hy
  rw [simplexCoefficient_readback x d n hn k k s hs a p U hU f hf
    (fun z hz _ => hsrc z hz) (fun z hz _ => hread z hz) y hy (hsub hy)]

/-- Affine chart maps use their literal constant derivative. -/
theorem simplexIntegral_affine_chart (k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋k⦌))
    (hs : letI := capFilledChartedSpace x d n hn;
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k⦌) s)
    (a : SC01.OmegaF x d n hn k) :
    letI := capFilledChartedSpace x d n hn;
    ∀ (p : SC01.Filled x d n) (b : E4) (L : IF01.Coordinates k →L[ℝ] E4),
    (∀ y (hy : y ∈ IF01.coordinateSimplex k),
      (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋k⦌) s)
        (affineSimplexPoint k y hy) ∈ (extChartAt (𝓡∂4) p).source) →
    (∀ y (hy : y ∈ IF01.coordinateSimplex k),
      b + L y = extChartAt (𝓡∂4) p
        ((TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋k⦌) s)
          (affineSimplexPoint k y hy))) →
    simplexIntegral x d n hn k s hs a =
      ∫ y in IF01.coordinateSimplex k,
        ((SC01.nativeCoordinate (𝓡∂4) k a.val p (b + L y)).compContinuousLinearMap L)
          (Pi.basisFun ℝ (Fin k)) := by
  letI := capFilledChartedSpace x d n hn
  intro p b L hsrc hread
  rw [simplexIntegral_single_chart x d n hn k s hs a p univ isOpen_univ
    (subset_univ _) (fun y => b + L y) (contDiff_const.add L.contDiff).contDiffOn hsrc hread]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [((L.hasFDerivAt).const_add b).fderiv]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
