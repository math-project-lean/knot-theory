import P029BoundaryAnalyticAffine
import SC221030WithinTransitionCompositionV2
import SC221030SmoothClosedDescentV2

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
open SourceCapFilledChartedSpace
/-- Smooth-within, hence continuous through the closed source faces, for
an actual local chart pullback of the original OmegaF form. -/
theorem actual_local_closed_pullback_smooth
 (M : Type) [TopologicalSpace M] [ChartedSpace (Fin 3 → ℝ) M] [IsManifold (𝓘(ℝ,Fin 3 → ℝ)) ∞ M] (m k : ℕ)
 (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋m⦌))
 (omega : SC01.NativeSmooth (M := M) (𝓘(ℝ,Fin 3 → ℝ)) k) (p : M)
 (U : Set (IF01.Coordinates m)) (hU : IsOpen U)
 (f : IF01.Coordinates m → (Fin 3 → ℝ)) (hf : ContDiffOn ℝ ∞ f U)
 (hsrc : ∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ U →
    (TopCat.toSSetObjEquiv (TopCat.of (M)) (Opposite.op ⦋m⦌) s)
      (affineSimplexPoint m y hy) ∈ (extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p).source)
 (hread : ∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ U → f y = extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p
    ((TopCat.toSSetObjEquiv (TopCat.of (M)) (Opposite.op ⦋m⦌) s)
      (affineSimplexPoint m y hy))) :
 ContDiffOn ℝ ∞ (fun y =>
  (SC01.nativeCoordinate (𝓘(ℝ,Fin 3 → ℝ)) k omega.val p (f y)).compContinuousLinearMap (fderiv ℝ f y))
  (IF01.coordinateSimplex m ∩ U) := by

 have hm : MapsTo f (IF01.coordinateSimplex m ∩ U) (extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p).target := by
   intro y hy
   rw [hread y hy.1 hy.2]
   exact (extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p).map_source (hsrc y hy.1 hy.2)
 have ha := (omega.property p).comp (hf.mono inter_subset_right) hm
 have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) (IF01.coordinateSimplex m ∩ U) := (hf.fderiv_of_isOpen (m := ∞) hU (by simp)).mono inter_subset_right
 exact SC01.contDiffOn_alternatingPullback ha hd
#print axioms actual_local_closed_pullback_smooth

end OriginalProof0


section OriginalProof1

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
/-- Two DIFFERENT target-chart extensions of the SAME original simplex give the
SAME pullback of the SAME original form on the CLOSED affine source simplex.
No globally smooth sigma or independently supplied pullback is assumed. -/
theorem actual_different_charts_closed_independence
 (M : Type) [TopologicalSpace M] [ChartedSpace (Fin 3 → ℝ) M] [IsManifold (𝓘(ℝ,Fin 3 → ℝ)) ∞ M] (m k : ℕ)
 (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋m⦌))
 (omega : SC01.NativeSmooth (M := M) (𝓘(ℝ,Fin 3 → ℝ)) k) (p q : M)
 (U V : Set (IF01.Coordinates m)) (hU : IsOpen U) (hV : IsOpen V)
 (f g : IF01.Coordinates m → (Fin 3 → ℝ))
 (hfSmooth : ContDiffOn ℝ ∞ f U) (hgSmooth : ContDiffOn ℝ ∞ g V)
 (hf : ∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ U → f y = extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p
    ((TopCat.toSSetObjEquiv (TopCat.of (M)) (Opposite.op ⦋m⦌) s)
      (affineSimplexPoint m y hy)))
 (hsrcp : ∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ U →
    ((TopCat.toSSetObjEquiv (TopCat.of (M)) (Opposite.op ⦋m⦌) s)
      (affineSimplexPoint m y hy)) ∈ (extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p).source)
 (hsrcq : ∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ V →
    ((TopCat.toSSetObjEquiv (TopCat.of (M)) (Opposite.op ⦋m⦌) s)
      (affineSimplexPoint m y hy)) ∈ (extChartAt (𝓘(ℝ,Fin 3 → ℝ)) q).source)
 (hg : ∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ V → g y = extChartAt (𝓘(ℝ,Fin 3 → ℝ)) q
    ((TopCat.toSSetObjEquiv (TopCat.of (M)) (Opposite.op ⦋m⦌) s)
      (affineSimplexPoint m y hy)))
 (z : IF01.Coordinates m) (hz : z ∈ IF01.coordinateSimplex m)
 (hzU : z ∈ U) (hzV : z ∈ V) :
 (SC01.nativeCoordinate (𝓘(ℝ,Fin 3 → ℝ)) k omega.val p (f z)).compContinuousLinearMap (fderiv ℝ f z) =
 (SC01.nativeCoordinate (𝓘(ℝ,Fin 3 → ℝ)) k omega.val q (g z)).compContinuousLinearMap (fderiv ℝ g z) := by
 classical

 have cf := (actual_local_closed_pullback_smooth M m k s omega p U hU f hfSmooth hsrcp hf).continuousOn
 have cg := (actual_local_closed_pullback_smooth M m k s omega q V hV g hgSmooth hsrcq hg).continuousOn
 apply affine_closed_continuous_gluing m U V hU hV _ _ cf cg _ z hz hzU hzV
 intro y hy hu hv
 let S := interior (IF01.coordinateSimplex m) ∩ U ∩ V
 have hS : IsOpen S := (isOpen_interior.inter hU).inter hV
 have hyS : y ∈ S := ⟨⟨hy,hu⟩,hv⟩
 let t : IF01.Coordinates m → M := fun v =>
   if h : v ∈ IF01.coordinateSimplex m then
     (TopCat.toSSetObjEquiv (TopCat.of (M)) (Opposite.op ⦋m⦌) s)
       (affineSimplexPoint m v h) else p
 apply actual_open_source_chart_independence (𝓘(ℝ,Fin 3 → ℝ)) k omega.val p q S hS t f g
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

end OriginalProof1

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029BoundaryAnalytic
