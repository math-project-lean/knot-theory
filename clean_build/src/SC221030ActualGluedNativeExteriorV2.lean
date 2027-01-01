import SC221030ActualLocalOnlyGluedPullbackV2
import SC221030WithinCoordinateExteriorV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Filter Manifold Convexity CategoryTheory
open scoped ContDiff Manifold Simplicial Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
def ActualAffineReadback
 (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) (m k : ℕ)
 (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋m⦌))
 (omega : SC01.OmegaF x d n hn k)
 (alpha : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ) : Prop :=
 letI := capFilledChartedSpace x d n hn;
 ∀ (p : SC01.Filled x d n) (U : Set (IF01.Coordinates m)), IsOpen U →
 ∀ (f : IF01.Coordinates m → E4), ContDiffOn ℝ ∞ f U →
 (∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ U →
  (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋m⦌) s)
    (affineSimplexPoint m y hy) ∈ (extChartAt (𝓡∂4) p).source) →
 (∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ U →
  f y = extChartAt (𝓡∂4) p
   ((TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋m⦌) s)
    (affineSimplexPoint m y hy))) →
 ∀ z ∈ IF01.coordinateSimplex m, z ∈ U → alpha z =
  (SC01.nativeCoordinate (𝓡∂4) k omega.val p (f z)).compContinuousLinearMap (fderiv ℝ f z)

/-- BOTH glued original pullbacks, with original native exterior derivative
on the source interior. The same local-only simplex supplies every patch. -/
theorem actual_glued_pullback_native_D
 (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) (m k : ℕ)
 (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋m⦌))
 (hs : letI := capFilledChartedSpace x d n hn;
   SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋m⦌) s)
 (omega : SC01.OmegaF x d n hn k) :
 letI := capFilledChartedSpace x d n hn;
 letI := capFilledIsManifold x d n hn;
 ∃ (alpha : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ)
   (beta : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin (k+1)]→L[ℝ] ℂ),
 ContDiffOn ℝ ∞ alpha (IF01.coordinateSimplex m) ∧
 ContDiffOn ℝ ∞ beta (IF01.coordinateSimplex m) ∧
 ActualAffineReadback x d n hn m k s omega alpha ∧
 ActualAffineReadback x d n hn m (k+1) s (SC01.nativeD (𝓡∂4) k omega) beta ∧
 ∀ z ∈ interior (IF01.coordinateSimplex m),
   extDerivWithin alpha (interior (IF01.coordinateSimplex m)) z = beta z := by
 let := capFilledChartedSpace x d n hn
 let := capFilledIsManifold x d n hn
 obtain ⟨alpha,ha,ra⟩ := actual_local_only_pullback_glued x d n hn m k s hs omega
 obtain ⟨beta,hb,rb⟩ := actual_local_only_pullback_glued x d n hn m (k+1) s hs (SC01.nativeD (𝓡∂4) k omega)
 refine ⟨alpha,beta,ha,hb,ra,rb,?_⟩
 intro z hz
 obtain ⟨p,U,hU,hzU,f,hf,hsrc,hread⟩ :=
   actual_local_affine_extension x d n hn m s hs z (interior_subset hz)
 have hf' : ContDiffOn ℝ ∞ f U := fun y hy => (hf y hy).contDiffWithinAt
 let S := interior (IF01.coordinateSimplex m) ∩ U
 have hS : IsOpen S := isOpen_interior.inter hU
 have hzS : z ∈ S := ⟨hz,hzU⟩
 have hm : MapsTo f S (extChartAt (𝓡∂4) p).target := by
   intro y hy
   rw [hread y (interior_subset hy.1) hy.2]
   exact (extChartAt (𝓡∂4) p).map_source (hsrc y (interior_subset hy.1) hy.2)
 have he : EqOn alpha
   (fun y => (SC01.nativeCoordinate (𝓡∂4) k omega.val p (f y)).compContinuousLinearMap (fderiv ℝ f y)) S := by
   intro y hy
   exact ra p U hU f hf' hsrc hread y (interior_subset hy.1) hy.2
 have hd := actual_coordinate_within_D (𝓡∂4) k omega p S hS f (hf'.mono inter_subset_right) hm z hzS
 have hfd := fderivWithin_subset (show S ⊆ interior (IF01.coordinateSimplex m) from inter_subset_left)
   (hS.uniqueDiffOn z hzS) (((ha.mono interior_subset) z hz).differentiableWithinAt (by simp))
 calc
   _ = extDerivWithin alpha S z := by unfold extDerivWithin; rw [hfd]
   _ = _ := by
     rw [extDerivWithin_congr' he hzS, hd]
     exact (rb p U hU f hf' hsrc hread z (interior_subset hz) hzU).symm
#print axioms ActualAffineReadback
#print axioms actual_glued_pullback_native_D
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
