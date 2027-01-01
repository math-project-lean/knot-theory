import SC221030DifferentChartsClosedIndependenceV3
import SC221030SmoothClosedDescentV2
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
/-- Genuine closed-source coefficient field from ONE original local-only
admissible simplex and ONE original form. All local target charts read back
this SAME field; no global target chart or global smooth sigma is assumed. -/
theorem actual_local_only_pullback_glued
 (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) (m k : ℕ)
 (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋m⦌))
 (hs : letI := capFilledChartedSpace x d n hn;
   SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋m⦌) s)
 (omega : SC01.OmegaF x d n hn k) :
 letI := capFilledChartedSpace x d n hn;
 ∃ alpha : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ,
 ContDiffOn ℝ ∞ alpha (IF01.coordinateSimplex m) ∧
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
  (SC01.nativeCoordinate (𝓡∂4) k omega.val p (f z)).compContinuousLinearMap (fderiv ℝ f z) := by
 let := capFilledChartedSpace x d n hn
 classical
 choose p U hU hi f hf hp hread using
   (fun z : IF01.coordinateSimplex m => actual_local_affine_extension x d n hn m s hs z.val z.property)
 have hf' : ∀ i, ContDiffOn ℝ ∞ (f i) (U i) :=
   fun i y hy => (hf i y hy).contDiffWithinAt
 let A := fun (i : IF01.coordinateSimplex m) y =>
   (SC01.nativeCoordinate (𝓡∂4) k omega.val (p i) (f i y)).compContinuousLinearMap (fderiv ℝ (f i) y)
 have hA : ∀ i, ContDiffOn ℝ ∞ (A i) (IF01.coordinateSimplex m ∩ U i) := by
   intro i
   exact actual_local_closed_pullback_smooth x d n hn m k s omega (p i) (U i) (hU i) (f i) (hf' i) (hp i) (hread i)
 have hcompat : ∀ i j y, y ∈ IF01.coordinateSimplex m → y ∈ U i → y ∈ U j → A i y = A j y := by
   intro i j y hy hui huj
   exact actual_different_charts_closed_independence x d n hn m k s omega (p i) (p j)
     (U i) (U j) (hU i) (hU j) (f i) (f j) (hf' i) (hf' j)
     (hread i) (hp i) (hp j) (hread j) y hy hui huj
 obtain ⟨alpha,ha,hformula⟩ := smooth_closed_descent m U hU hi A hA hcompat
 refine ⟨alpha,ha,?_⟩
 intro q V hV g hg hq hgread z hz hzV
 let i : IF01.coordinateSimplex m := ⟨z,hz⟩
 rw [hformula i z hz (hi i)]
 exact actual_different_charts_closed_independence x d n hn m k s omega (p i) q
   (U i) V (hU i) hV (f i) g (hf' i) hg
   (hread i) (hp i) hq hgread z hz (hi i) hzV
#print axioms actual_local_only_pullback_glued
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
