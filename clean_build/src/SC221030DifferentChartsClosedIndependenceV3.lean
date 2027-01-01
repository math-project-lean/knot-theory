import SC221030ClosedContinuousGluing
import SC221030WithinTransitionCompositionV2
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
/-- Two DIFFERENT target-chart extensions of the SAME original simplex give the
SAME pullback of the SAME original form on the CLOSED affine source simplex.
No globally smooth sigma or independently supplied pullback is assumed. -/
theorem actual_different_charts_closed_independence
 (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) (m k : ℕ)
 (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋m⦌))
 (omega : SC01.OmegaF x d n hn k) (p q : SC01.Filled x d n)
 (U V : Set (IF01.Coordinates m)) (hU : IsOpen U) (hV : IsOpen V)
 (f g : IF01.Coordinates m → E4)
 (hfSmooth : ContDiffOn ℝ ∞ f U) (hgSmooth : ContDiffOn ℝ ∞ g V)
 (hf : letI := capFilledChartedSpace x d n hn;
   ∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ U → f y = extChartAt (𝓡∂4) p
    ((TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋m⦌) s)
      (affineSimplexPoint m y hy)))
 (hsrcp : letI := capFilledChartedSpace x d n hn;
   ∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ U →
    ((TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋m⦌) s)
      (affineSimplexPoint m y hy)) ∈ (extChartAt (𝓡∂4) p).source)
 (hsrcq : letI := capFilledChartedSpace x d n hn;
   ∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ V →
    ((TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋m⦌) s)
      (affineSimplexPoint m y hy)) ∈ (extChartAt (𝓡∂4) q).source)
 (hg : letI := capFilledChartedSpace x d n hn;
   ∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ V → g y = extChartAt (𝓡∂4) q
    ((TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋m⦌) s)
      (affineSimplexPoint m y hy)))
 (z : IF01.Coordinates m) (hz : z ∈ IF01.coordinateSimplex m)
 (hzU : z ∈ U) (hzV : z ∈ V) :
 letI := capFilledChartedSpace x d n hn;
 (SC01.nativeCoordinate (𝓡∂4) k omega.val p (f z)).compContinuousLinearMap (fderiv ℝ f z) =
 (SC01.nativeCoordinate (𝓡∂4) k omega.val q (g z)).compContinuousLinearMap (fderiv ℝ g z) := by
 classical
 let := capFilledChartedSpace x d n hn
 let := capFilledIsManifold x d n hn
 have cf := (actual_local_closed_pullback_smooth x d n hn m k s omega p U hU f hfSmooth hsrcp hf).continuousOn
 have cg := (actual_local_closed_pullback_smooth x d n hn m k s omega q V hV g hgSmooth hsrcq hg).continuousOn
 apply affine_closed_continuous_gluing m U V hU hV _ _ cf cg _ z hz hzU hzV
 intro y hy hu hv
 let S := interior (IF01.coordinateSimplex m) ∩ U ∩ V
 have hS : IsOpen S := (isOpen_interior.inter hU).inter hV
 have hyS : y ∈ S := ⟨⟨hy,hu⟩,hv⟩
 let t : IF01.Coordinates m → SC01.Filled x d n := fun v =>
   if h : v ∈ IF01.coordinateSimplex m then
     (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋m⦌) s)
       (affineSimplexPoint m v h) else p
 apply actual_open_source_chart_independence (𝓡∂4) k omega.val p q S hS t f g
   (hfSmooth.mono (fun _ h => h.1.2)) (hgSmooth.mono (fun _ h => h.2))
   _ _ _ _ y hyS
 · intro v h
   simpa only [t, dite_eq_left (interior_subset h.1.1)] using hsrcp v (interior_subset h.1.1) h.1.2
 · intro v h
   simpa only [t, dite_eq_left (interior_subset h.1.1)] using hsrcq v (interior_subset h.1.1) h.2
 · intro v h
   simpa only [t, dite_eq_left (interior_subset h.1.1)] using hf v (interior_subset h.1.1) h.1.2
 · intro v h
   simpa only [t, dite_eq_left (interior_subset h.1.1)] using hg v (interior_subset h.1.1) h.2
#print axioms actual_different_charts_closed_independence
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
