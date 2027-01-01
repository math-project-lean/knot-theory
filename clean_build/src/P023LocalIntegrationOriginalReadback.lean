import P023LocalIntegrationRelative

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Manifold Convexity
open scoped Simplicial ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023LocalIntegration
open SC20Actual SC22 SC22R1
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- The generic construction specializes to the exact adopted SC22 simplex
integral. Equality is proved through the same chart-coefficient readback. -/
theorem original_simplexIntegral (k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))) _⦋k⦌)
    (hs : letI := capFilledChartedSpace x d n hn
      hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k⦌) s)
    (a : SC01.OmegaF x d n hn k) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    simplexIntegral (SC01.Filled x d n) k s hs a =
      SC22R1.simplexIntegral x d n hn k s hs a := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  symm
  apply SC22R1.simplexIntegral_readback
  exact simplexCoefficient_readback (SC01.Filled x d n) k k s hs a

/-- Restriction of a genuine global SC01 form integrates to the exact original
SC22 value on its literal image simplex. Both smoothness witnesses are retained. -/
theorem localSimplex_restrict_global (O : TopologicalSpace.Opens (SC01.Filled x d n))
    (k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of O)) _⦋k⦌)
    (t : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))) _⦋k⦌)
    (hs : letI := capFilledChartedSpace x d n hn
      hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k⦌) s)
    (ht : letI := capFilledChartedSpace x d n hn
      hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k⦌) t)
    (hpost : ∀ (y : IF01.Coordinates k) (hy : y ∈ IF01.coordinateSimplex k),
      (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋k⦌) t)
        (affineSimplexPoint k y hy) =
        ((TopCat.toSSetObjEquiv (TopCat.of O) (Opposite.op ⦋k⦌) s)
          (affineSimplexPoint k y hy)).val)
    (a : SC01.OmegaF x d n hn k) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    simplexIntegral O k s hs (DR01.restrictFilled x d n hn O k a) =
      SC22R1.simplexIntegral x d n hn k t ht a := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact (simplexIntegral_natural_of_pointwise O (SC01.Filled x d n)
    Subtype.val contMDiff_subtype_val k s t hs ht hpost a).trans
    (original_simplexIntegral x d n hn k t ht a)

#print axioms original_simplexIntegral
#print axioms localSimplex_restrict_global
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023LocalIntegration
