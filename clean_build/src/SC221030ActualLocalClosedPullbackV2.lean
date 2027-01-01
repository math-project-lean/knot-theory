import SC221030ActualAffineSimplexV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Manifold Convexity CategoryTheory
open scoped ContDiff Manifold Simplicial Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace
/-- Smooth-within, hence continuous through the closed source faces, for
an actual local chart pullback of the original OmegaF form. -/
theorem actual_local_closed_pullback_smooth
 (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) (m k : ℕ)
 (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋m⦌))
 (omega : SC01.OmegaF x d n hn k) (p : SC01.Filled x d n)
 (U : Set (IF01.Coordinates m)) (hU : IsOpen U)
 (f : IF01.Coordinates m → E4) (hf : ContDiffOn ℝ ∞ f U)
 (hsrc : letI := capFilledChartedSpace x d n hn;
   ∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ U →
    (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋m⦌) s)
      (affineSimplexPoint m y hy) ∈ (extChartAt (𝓡∂4) p).source)
 (hread : letI := capFilledChartedSpace x d n hn;
   ∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ U → f y = extChartAt (𝓡∂4) p
    ((TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋m⦌) s)
      (affineSimplexPoint m y hy))) :
 letI := capFilledChartedSpace x d n hn;
 ContDiffOn ℝ ∞ (fun y =>
  (SC01.nativeCoordinate (𝓡∂4) k omega.val p (f y)).compContinuousLinearMap (fderiv ℝ f y))
  (IF01.coordinateSimplex m ∩ U) := by
 let := capFilledChartedSpace x d n hn
 have hm : MapsTo f (IF01.coordinateSimplex m ∩ U) (extChartAt (𝓡∂4) p).target := by
   intro y hy
   rw [hread y hy.1 hy.2]
   exact (extChartAt (𝓡∂4) p).map_source (hsrc y hy.1 hy.2)
 have ha := (omega.property p).comp (hf.mono inter_subset_right) hm
 have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) (IF01.coordinateSimplex m ∩ U) := (hf.fderiv_of_isOpen (m := ∞) hU (by simp)).mono inter_subset_right
 exact SC01.contDiffOn_alternatingPullback ha hd
#print axioms actual_local_closed_pullback_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
