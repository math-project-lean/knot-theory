import P029BoundaryAnalyticSimplex
import P023LocalIntegrationOriginalReadback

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029BoundaryNaturality
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SC22R1 SC22 SC20Actual

variable (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (Fin 3 → ℝ) M] [ChartedSpace (EuclideanHalfSpace 4) N]
  [IsManifold (𝓘(ℝ,Fin 3 → ℝ)) ∞ M] [IsManifold (𝓡∂4) ∞ N]
  (P : M → N) (hP : ContMDiff (𝓘(ℝ,Fin 3 → ℝ)) (𝓡∂4) ∞ P)

/-- Native pullback chain rule on an open part of the genuine source.
The target points may remain on the actual boundary. -/
theorem open_source_pullback
    (m k : ℕ) (omega : SC01.NativeSmooth (M := N) (𝓡∂4) k) (p : M) (q : N)
    (S : Set (IF01.Coordinates m)) (hS : IsOpen S)
    (t : IF01.Coordinates m → M)
    (f : IF01.Coordinates m → (Fin 3 → ℝ)) (g : IF01.Coordinates m → E4)
    (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S)
    (hp : ∀ y ∈ S, t y ∈ (extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p).source)
    (hq : ∀ y ∈ S, P (t y) ∈ (extChartAt (𝓡∂4) q).source)
    (hfp : ∀ y ∈ S, f y = extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p (t y))
    (hgq : ∀ y ∈ S, g y = extChartAt (𝓡∂4) q (P (t y)))
    (z : IF01.Coordinates m) (hz : z ∈ S) :
    (SC01.nativeCoordinate (𝓘(ℝ,Fin 3 → ℝ)) k (SC01.nativeSmoothPullback (𝓡∂4) (𝓘(ℝ,Fin 3 → ℝ)) hP k omega).val p (f z)).compContinuousLinearMap
      (fderiv ℝ f z) =
    (SC01.nativeCoordinate (𝓡∂4) k omega.val q (g z)).compContinuousLinearMap
      (fderiv ℝ g z) := by

  let C := SC01.coordMap (𝓡∂4) (𝓘(ℝ,Fin 3 → ℝ)) P p q
  let T := SC01.mapDomain (𝓡∂4) (𝓘(ℝ,Fin 3 → ℝ)) P p q
  have hm : MapsTo f S T := by
    intro y hy
    change f y ∈ (extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p).target ∧
      P ((extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p).symm (f y)) ∈ (extChartAt (𝓡∂4) q).source
    rw [hfp y hy]
    exact ⟨(extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p).map_source (hp y hy), by
      simpa only [(extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p).left_inv (hp y hy)] using hq y hy⟩
  have he : ∀ y ∈ S, C (f y) = g y := by
    intro y hy
    change extChartAt (𝓡∂4) q (P ((extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p).symm (f y))) = g y
    rw [hfp y hy, (extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p).left_inv (hp y hy), hgq y hy]
  have hc : ContDiffOn ℝ ∞ C T := SC01.coordMap_contDiffOn (𝓡∂4) (𝓘(ℝ,Fin 3 → ℝ)) hP p q
  have hdf := ((hf z hz).contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)
  have hdg := ((hg z hz).contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)
  have hcD := ((hc (f z) (hm hz)).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hcomp := hcD.comp z hdf.hasFDerivAt.hasFDerivWithinAt hm
  have hgg := hcomp.congr (fun y hy => (he y hy).symm) (he z hz).symm
  have hd := hgg.fderivWithin (hS.uniqueDiffOn z hz)
  rw [fderivWithin_eq_fderiv (hS.uniqueDiffOn z hz) hdg] at hd
  change (SC01.nativeCoordinate (𝓘(ℝ,Fin 3 → ℝ)) k
    (SC01.rawPullback (𝓡∂4) (𝓘(ℝ,Fin 3 → ℝ)) P k omega.val) p (f z)).compContinuousLinearMap
      (fderiv ℝ f z) = _
  rw [SC01.nativeCoordinate_rawPullback (𝓡∂4) (𝓘(ℝ,Fin 3 → ℝ)) hP p q k omega.val (hm hz)]
  change ((SC01.nativeCoordinate (𝓡∂4) k omega.val q (C (f z))).compContinuousLinearMap
      (fderivWithin ℝ C T (f z))).compContinuousLinearMap (fderiv ℝ f z) = _
  rw [he z hz, hd]
  rfl

/-- Mixed-model naturality for the original boundary inclusion. The two
simplices are linked by literal pointwise composition. -/
theorem affineReadback_pullback_interior
    (m k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋m⦌))
    (t : (TopCat.toSSet.obj (TopCat.of N)).obj (Opposite.op ⦋m⦌))
    (hs : SC20Actual.hasSmoothNeighborhood (𝓘(ℝ,Fin 3 → ℝ)) (Opposite.op ⦋m⦌) s)
    (ht : SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋m⦌) t)
    (hpost : ∀ (y : IF01.Coordinates m) (hy : y ∈ IF01.coordinateSimplex m),
      (TopCat.toSSetObjEquiv (TopCat.of N) (Opposite.op ⦋m⦌) t)
        (affineSimplexPoint m y hy) = P
          ((TopCat.toSSetObjEquiv (TopCat.of (M)) (Opposite.op ⦋m⦌) s)
            (affineSimplexPoint m y hy)))
    (omega : SC01.NativeSmooth (M := N) (𝓡∂4) k)
    (a b : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ)
    (ha : P029BoundaryAnalytic.ActualAffineReadback M m k s (SC01.nativeSmoothPullback (𝓡∂4) (𝓘(ℝ,Fin 3 → ℝ)) hP k omega) a)
    (hb : P023LocalIntegration.ActualAffineReadback N m k t omega b) :
    EqOn a b (interior (IF01.coordinateSimplex m)) := by

  intro z hz
  have hzK := interior_subset hz
  obtain ⟨p,U,hU,hzU,f,hf,hsrc,hread⟩ :=
    P029BoundaryAnalytic.actual_local_affine_extension M m s hs z hzK
  obtain ⟨q,V,hV,hzV,g,hg,hsrcg,hreadg⟩ :=
    P023LocalIntegration.actual_local_affine_extension N m t ht z hzK
  have hf' : ContDiffOn ℝ ∞ f U := fun y hy => (hf y hy).contDiffWithinAt
  have hg' : ContDiffOn ℝ ∞ g V := fun y hy => (hg y hy).contDiffWithinAt
  let S := interior (IF01.coordinateSimplex m) ∩ U ∩ V
  have hS : IsOpen S := (isOpen_interior.inter hU).inter hV
  have hzS : z ∈ S := ⟨⟨hz,hzU⟩,hzV⟩
  let u : IF01.Coordinates m → M := fun y => (extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p).symm (f y)
  have hu : ∀ y (hy : y ∈ S), u y =
      (TopCat.toSSetObjEquiv (TopCat.of (M)) (Opposite.op ⦋m⦌) s)
        (affineSimplexPoint m y (interior_subset hy.1.1)) := by
    intro y hy
    dsimp [u]
    rw [hread y (interior_subset hy.1.1) hy.1.2]
    exact (extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p).left_inv (hsrc y (interior_subset hy.1.1) hy.1.2)
  have hp : ∀ y ∈ S, u y ∈ (extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p).source := by
    intro y hy
    rw [hu y hy]
    exact hsrc y (interior_subset hy.1.1) hy.1.2
  have hq : ∀ y ∈ S, P (u y) ∈ (extChartAt (𝓡∂4) q).source := by
    intro y hy
    rw [hu y hy, ← hpost y (interior_subset hy.1.1)]
    exact hsrcg y (interior_subset hy.1.1) hy.2
  have hfp : ∀ y ∈ S, f y = extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p (u y) := by
    intro y hy
    rw [hu y hy]
    exact hread y (interior_subset hy.1.1) hy.1.2
  have hgq : ∀ y ∈ S, g y = extChartAt (𝓡∂4) q (P (u y)) := by
    intro y hy
    rw [hu y hy, ← hpost y (interior_subset hy.1.1)]
    exact hreadg y (interior_subset hy.1.1) hy.2
  rw [ha p U hU f hf' hsrc hread z hzK hzU,
    hb q V hV g hg' hsrcg hreadg z hzK hzV]
  exact open_source_pullback M N P hP m k omega p q S hS u f g
    (hf'.mono (fun _ hy => hy.1.2)) (hg'.mono (fun _ hy => hy.2))
    hp hq hfp hgq z hzS

theorem simplexIntegral_natural_of_pointwise
    (k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋k⦌))
    (t : (TopCat.toSSet.obj (TopCat.of N)).obj (Opposite.op ⦋k⦌))
    (hs : SC20Actual.hasSmoothNeighborhood (𝓘(ℝ,Fin 3 → ℝ)) (Opposite.op ⦋k⦌) s)
    (ht : SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k⦌) t)
    (hpost : ∀ (y : IF01.Coordinates k) (hy : y ∈ IF01.coordinateSimplex k),
      (TopCat.toSSetObjEquiv (TopCat.of N) (Opposite.op ⦋k⦌) t)
        (affineSimplexPoint k y hy) = P
          ((TopCat.toSSetObjEquiv (TopCat.of (M)) (Opposite.op ⦋k⦌) s)
            (affineSimplexPoint k y hy)))
    (omega : SC01.NativeSmooth (M := N) (𝓡∂4) k) :
    P029BoundaryAnalytic.simplexIntegral M k s hs (SC01.nativeSmoothPullback (𝓡∂4) (𝓘(ℝ,Fin 3 → ℝ)) hP k omega) =
      P023LocalIntegration.simplexIntegral N k t ht omega := by
  apply coefficientIntegral_congr
  have he := affineReadback_pullback_interior M N P hP k k s t hs ht hpost omega
    _ _ (P029BoundaryAnalytic.simplexCoefficient_readback M k k s hs (SC01.nativeSmoothPullback (𝓡∂4) (𝓘(ℝ,Fin 3 → ℝ)) hP k omega))
    (P023LocalIntegration.simplexCoefficient_readback N k k t ht omega)
  have ha := (P029BoundaryAnalytic.simplexCoefficient_smooth M k k s hs
    (SC01.nativeSmoothPullback (𝓡∂4) (𝓘(ℝ,Fin 3 → ℝ)) hP k omega)).continuousOn
  have hb := (P023LocalIntegration.simplexCoefficient_smooth N k k t ht omega).continuousOn
  intro z hz
  exact affine_closed_continuous_gluing k univ univ isOpen_univ isOpen_univ _ _
    (ha.mono inter_subset_left) (hb.mono inter_subset_left)
    (fun y hy _ _ => he hy) z hz (mem_univ _) (mem_univ _)

#print axioms open_source_pullback
#print axioms affineReadback_pullback_interior
#print axioms simplexIntegral_natural_of_pointwise

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029BoundaryNaturality
