import P029BoundaryAnalyticCharts
import SC221030WithinCoordinateExteriorV2

/-! Original SC22 coefficient integration specialized to the actual boundary model.
The proof follows the adopted P023 local construction with model 𝓘(ℝ, Fin 3 → ℝ);
its coefficient integral, source orientation, and signed faces remain the original ones. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
open Set Function Filter Manifold Convexity CategoryTheory MeasureTheory
open scoped ContDiff Manifold Simplicial Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029BoundaryAnalytic
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SC22R1 SC22 SC20Actual

section OriginalProof0

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
/-- Genuine closed-source coefficient field from ONE original local-only
admissible simplex and ONE original form. All local target charts read back
this SAME field; no global target chart or global smooth sigma is assumed. -/
theorem actual_local_only_pullback_glued
 (M : Type) [TopologicalSpace M] [ChartedSpace (Fin 3 → ℝ) M] [IsManifold (𝓘(ℝ,Fin 3 → ℝ)) ∞ M] (m k : ℕ)
 (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋m⦌))
 (hs : SC20Actual.hasSmoothNeighborhood (𝓘(ℝ,Fin 3 → ℝ)) (Opposite.op ⦋m⦌) s)
 (omega : SC01.NativeSmooth (M := M) (𝓘(ℝ,Fin 3 → ℝ)) k) :
 ∃ alpha : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ,
 ContDiffOn ℝ ∞ alpha (IF01.coordinateSimplex m) ∧
 ∀ (p : M) (U : Set (IF01.Coordinates m)), IsOpen U →
 ∀ (f : IF01.Coordinates m → (Fin 3 → ℝ)), ContDiffOn ℝ ∞ f U →
 (∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ U →
  (TopCat.toSSetObjEquiv (TopCat.of (M)) (Opposite.op ⦋m⦌) s)
    (affineSimplexPoint m y hy) ∈ (extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p).source) →
 (∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ U →
  f y = extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p
   ((TopCat.toSSetObjEquiv (TopCat.of (M)) (Opposite.op ⦋m⦌) s)
    (affineSimplexPoint m y hy))) →
 ∀ z ∈ IF01.coordinateSimplex m, z ∈ U → alpha z =
  (SC01.nativeCoordinate (𝓘(ℝ,Fin 3 → ℝ)) k omega.val p (f z)).compContinuousLinearMap (fderiv ℝ f z) := by

 classical
 choose p U hU hi f hf hp hread using
   (fun z : IF01.coordinateSimplex m => actual_local_affine_extension M m s hs z.val z.property)
 have hf' : ∀ i, ContDiffOn ℝ ∞ (f i) (U i) :=
   fun i y hy => (hf i y hy).contDiffWithinAt
 let A := fun (i : IF01.coordinateSimplex m) y =>
   (SC01.nativeCoordinate (𝓘(ℝ,Fin 3 → ℝ)) k omega.val (p i) (f i y)).compContinuousLinearMap (fderiv ℝ (f i) y)
 have hA : ∀ i, ContDiffOn ℝ ∞ (A i) (IF01.coordinateSimplex m ∩ U i) := by
   intro i
   exact actual_local_closed_pullback_smooth M m k s omega (p i) (U i) (hU i) (f i) (hf' i) (hp i) (hread i)
 have hcompat : ∀ i j y, y ∈ IF01.coordinateSimplex m → y ∈ U i → y ∈ U j → A i y = A j y := by
   intro i j y hy hui huj
   exact actual_different_charts_closed_independence M m k s omega (p i) (p j)
     (U i) (U j) (hU i) (hU j) (f i) (f j) (hf' i) (hf' j)
     (hread i) (hp i) (hp j) (hread j) y hy hui huj
 obtain ⟨alpha,ha,hformula⟩ := smooth_closed_descent m U hU hi A hA hcompat
 refine ⟨alpha,ha,?_⟩
 intro q V hV g hg hq hgread z hz hzV
 let i : IF01.coordinateSimplex m := ⟨z,hz⟩
 rw [hformula i z hz (hi i)]
 exact actual_different_charts_closed_independence M m k s omega (p i) q
   (U i) V (hU i) hV (f i) g (hf' i) hg
   (hread i) (hp i) hq hgread z hz (hi i) hzV
#print axioms actual_local_only_pullback_glued

end OriginalProof0


section OriginalProof1

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
def ActualAffineReadback
 (M : Type) [TopologicalSpace M] [ChartedSpace (Fin 3 → ℝ) M] [IsManifold (𝓘(ℝ,Fin 3 → ℝ)) ∞ M] (m k : ℕ)
 (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋m⦌))
 (omega : SC01.NativeSmooth (M := M) (𝓘(ℝ,Fin 3 → ℝ)) k)
 (alpha : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ) : Prop :=
 ∀ (p : M) (U : Set (IF01.Coordinates m)), IsOpen U →
 ∀ (f : IF01.Coordinates m → (Fin 3 → ℝ)), ContDiffOn ℝ ∞ f U →
 (∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ U →
  (TopCat.toSSetObjEquiv (TopCat.of (M)) (Opposite.op ⦋m⦌) s)
    (affineSimplexPoint m y hy) ∈ (extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p).source) →
 (∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ U →
  f y = extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p
   ((TopCat.toSSetObjEquiv (TopCat.of (M)) (Opposite.op ⦋m⦌) s)
    (affineSimplexPoint m y hy))) →
 ∀ z ∈ IF01.coordinateSimplex m, z ∈ U → alpha z =
  (SC01.nativeCoordinate (𝓘(ℝ,Fin 3 → ℝ)) k omega.val p (f z)).compContinuousLinearMap (fderiv ℝ f z)

/-- BOTH glued original pullbacks, with original native exterior derivative
on the source interior. The same local-only simplex supplies every patch. -/
theorem actual_glued_pullback_native_D
 (M : Type) [TopologicalSpace M] [ChartedSpace (Fin 3 → ℝ) M] [IsManifold (𝓘(ℝ,Fin 3 → ℝ)) ∞ M] (m k : ℕ)
 (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋m⦌))
 (hs : SC20Actual.hasSmoothNeighborhood (𝓘(ℝ,Fin 3 → ℝ)) (Opposite.op ⦋m⦌) s)
 (omega : SC01.NativeSmooth (M := M) (𝓘(ℝ,Fin 3 → ℝ)) k) :
 ∃ (alpha : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ)
   (beta : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin (k+1)]→L[ℝ] ℂ),
 ContDiffOn ℝ ∞ alpha (IF01.coordinateSimplex m) ∧
 ContDiffOn ℝ ∞ beta (IF01.coordinateSimplex m) ∧
 ActualAffineReadback M m k s omega alpha ∧
 ActualAffineReadback M m (k+1) s (SC01.nativeD (𝓘(ℝ,Fin 3 → ℝ)) k omega) beta ∧
 ∀ z ∈ interior (IF01.coordinateSimplex m),
   extDerivWithin alpha (interior (IF01.coordinateSimplex m)) z = beta z := by

 obtain ⟨alpha,ha,ra⟩ := actual_local_only_pullback_glued M m k s hs omega
 obtain ⟨beta,hb,rb⟩ := actual_local_only_pullback_glued M m (k+1) s hs (SC01.nativeD (𝓘(ℝ,Fin 3 → ℝ)) k omega)
 refine ⟨alpha,beta,ha,hb,ra,rb,?_⟩
 intro z hz
 obtain ⟨p,U,hU,hzU,f,hf,hsrc,hread⟩ :=
   actual_local_affine_extension M m s hs z (interior_subset hz)
 have hf' : ContDiffOn ℝ ∞ f U := fun y hy => (hf y hy).contDiffWithinAt
 let S := interior (IF01.coordinateSimplex m) ∩ U
 have hS : IsOpen S := isOpen_interior.inter hU
 have hzS : z ∈ S := ⟨hz,hzU⟩
 have hm : MapsTo f S (extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p).target := by
   intro y hy
   rw [hread y (interior_subset hy.1) hy.2]
   exact (extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p).map_source (hsrc y (interior_subset hy.1) hy.2)
 have he : EqOn alpha
   (fun y => (SC01.nativeCoordinate (𝓘(ℝ,Fin 3 → ℝ)) k omega.val p (f y)).compContinuousLinearMap (fderiv ℝ f y)) S := by
   intro y hy
   exact ra p U hU f hf' hsrc hread y (interior_subset hy.1) hy.2
 have hd := actual_coordinate_within_D (𝓘(ℝ,Fin 3 → ℝ)) k omega p S hS f (hf'.mono inter_subset_right) hm z hzS
 have hfd := fderivWithin_subset (show S ⊆ interior (IF01.coordinateSimplex m) from inter_subset_left)
   (hS.uniqueDiffOn z hzS) (((ha.mono interior_subset) z hz).differentiableWithinAt (by simp))
 calc
   _ = extDerivWithin alpha S z := by unfold extDerivWithin; rw [hfd]
   _ = _ := by
     rw [extDerivWithin_congr' he hzS, hd]
     exact (rb p U hU f hf' hsrc hread z (interior_subset hz) hzU).symm
#print axioms ActualAffineReadback
#print axioms actual_glued_pullback_native_D

end OriginalProof1

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029BoundaryAnalytic
