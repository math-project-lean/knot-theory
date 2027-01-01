import SC22SimplexIntegral
import SC22DeckGeometry

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Manifold Convexity CategoryTheory MeasureTheory
open scoped ContDiff Manifold Simplicial Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFullDiskTransition
open SourceCapFilledDeckSmooth SC22Deck

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- Native pullback chain rule on an open part of the genuine source.
The target points may remain on the actual boundary. -/
theorem actual_open_source_positiveDeck
    (m k : ℕ) (omega : SC01.OmegaF x d n hn k) (p q : SC01.Filled x d n)
    (S : Set (IF01.Coordinates m)) (hS : IsOpen S)
    (t : IF01.Coordinates m → SC01.Filled x d n)
    (f g : IF01.Coordinates m → E4)
    (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S)
    (hp : letI := capFilledChartedSpace x d n hn;
      ∀ y ∈ S, t y ∈ (extChartAt (𝓡∂4) p).source)
    (hq : letI := capFilledChartedSpace x d n hn;
      ∀ y ∈ S, capFilledPositiveDeck x d n (t y) ∈ (extChartAt (𝓡∂4) q).source)
    (hfp : letI := capFilledChartedSpace x d n hn;
      ∀ y ∈ S, f y = extChartAt (𝓡∂4) p (t y))
    (hgq : letI := capFilledChartedSpace x d n hn;
      ∀ y ∈ S, g y = extChartAt (𝓡∂4) q (capFilledPositiveDeck x d n (t y)))
    (z : IF01.Coordinates m) (hz : z ∈ S) :
    letI := capFilledChartedSpace x d n hn;
    (SC01.nativeCoordinate (𝓡∂4) k (positiveFilledPullback x d n hn k omega).val p (f z)).compContinuousLinearMap
      (fderiv ℝ f z) =
    (SC01.nativeCoordinate (𝓡∂4) k omega.val q (g z)).compContinuousLinearMap
      (fderiv ℝ g z) := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  let P := capFilledPositiveDeck x d n
  let C := SC01.coordMap (𝓡∂4) (𝓡∂4) P p q
  let T := SC01.mapDomain (𝓡∂4) (𝓡∂4) P p q
  have hP := capFilledPositiveDeck_smooth x d n hn
  have hm : MapsTo f S T := by
    intro y hy
    change f y ∈ (extChartAt (𝓡∂4) p).target ∧
      P ((extChartAt (𝓡∂4) p).symm (f y)) ∈ (extChartAt (𝓡∂4) q).source
    rw [hfp y hy]
    exact ⟨(extChartAt (𝓡∂4) p).map_source (hp y hy), by
      simpa only [(extChartAt (𝓡∂4) p).left_inv (hp y hy)] using hq y hy⟩
  have he : ∀ y ∈ S, C (f y) = g y := by
    intro y hy
    change extChartAt (𝓡∂4) q (P ((extChartAt (𝓡∂4) p).symm (f y))) = g y
    rw [hfp y hy, (extChartAt (𝓡∂4) p).left_inv (hp y hy), hgq y hy]
  have hc : ContDiffOn ℝ ∞ C T := SC01.coordMap_contDiffOn (𝓡∂4) (𝓡∂4) hP p q
  have hdf := ((hf z hz).contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)
  have hdg := ((hg z hz).contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)
  have hcD := ((hc (f z) (hm hz)).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hcomp := hcD.comp z hdf.hasFDerivAt.hasFDerivWithinAt hm
  have hgg := hcomp.congr (fun y hy => (he y hy).symm) (he z hz).symm
  have hd := hgg.fderivWithin (hS.uniqueDiffOn z hz)
  rw [fderivWithin_eq_fderiv (hS.uniqueDiffOn z hz) hdg] at hd
  change (SC01.nativeCoordinate (𝓡∂4) k
    (SC01.rawPullback (𝓡∂4) (𝓡∂4) P k omega.val) p (f z)).compContinuousLinearMap
      (fderiv ℝ f z) = _
  rw [SC01.nativeCoordinate_rawPullback (𝓡∂4) (𝓡∂4) hP p q k omega.val (hm hz)]
  change ((SC01.nativeCoordinate (𝓡∂4) k omega.val q (C (f z))).compContinuousLinearMap
      (fderivWithin ℝ C T (f z))).compContinuousLinearMap (fderiv ℝ f z) = _
  rw [he z hz, hd]
  rfl

/-- Helper for the same original deck: the two given simplices are linked
by literal pointwise composition, not an equivariance assumption on forms. -/
theorem actualAffineReadback_positiveDeck_interior
    (m k : ℕ)
    (s t : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋m⦌))
    (hs : letI := capFilledChartedSpace x d n hn;
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋m⦌) s)
    (ht : letI := capFilledChartedSpace x d n hn;
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋m⦌) t)
    (hpost : ∀ (y : IF01.Coordinates m) (hy : y ∈ IF01.coordinateSimplex m),
      (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋m⦌) t)
        (affineSimplexPoint m y hy) = capFilledPositiveDeck x d n
          ((TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋m⦌) s)
            (affineSimplexPoint m y hy)))
    (omega : SC01.OmegaF x d n hn k)
    (a b : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ)
    (ha : ActualAffineReadback x d n hn m k s (positiveFilledPullback x d n hn k omega) a)
    (hb : ActualAffineReadback x d n hn m k t omega b) :
    EqOn a b (interior (IF01.coordinateSimplex m)) := by
  let := capFilledChartedSpace x d n hn
  intro z hz
  have hzK := interior_subset hz
  obtain ⟨p,U,hU,hzU,f,hf,hsrc,hread⟩ :=
    actual_local_affine_extension x d n hn m s hs z hzK
  obtain ⟨q,V,hV,hzV,g,hg,hsrcg,hreadg⟩ :=
    actual_local_affine_extension x d n hn m t ht z hzK
  have hf' : ContDiffOn ℝ ∞ f U := fun y hy => (hf y hy).contDiffWithinAt
  have hg' : ContDiffOn ℝ ∞ g V := fun y hy => (hg y hy).contDiffWithinAt
  let S := interior (IF01.coordinateSimplex m) ∩ U ∩ V
  have hS : IsOpen S := (isOpen_interior.inter hU).inter hV
  have hzS : z ∈ S := ⟨⟨hz,hzU⟩,hzV⟩
  let u : IF01.Coordinates m → SC01.Filled x d n := fun y => (extChartAt (𝓡∂4) p).symm (f y)
  have hu : ∀ y (hy : y ∈ S), u y =
      (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋m⦌) s)
        (affineSimplexPoint m y (interior_subset hy.1.1)) := by
    intro y hy
    dsimp [u]
    rw [hread y (interior_subset hy.1.1) hy.1.2]
    exact (extChartAt (𝓡∂4) p).left_inv (hsrc y (interior_subset hy.1.1) hy.1.2)
  have hp : ∀ y ∈ S, u y ∈ (extChartAt (𝓡∂4) p).source := by
    intro y hy
    rw [hu y hy]
    exact hsrc y (interior_subset hy.1.1) hy.1.2
  have hq : ∀ y ∈ S, capFilledPositiveDeck x d n (u y) ∈ (extChartAt (𝓡∂4) q).source := by
    intro y hy
    rw [hu y hy, ← hpost y (interior_subset hy.1.1)]
    exact hsrcg y (interior_subset hy.1.1) hy.2
  have hfp : ∀ y ∈ S, f y = extChartAt (𝓡∂4) p (u y) := by
    intro y hy
    rw [hu y hy]
    exact hread y (interior_subset hy.1.1) hy.1.2
  have hgq : ∀ y ∈ S, g y = extChartAt (𝓡∂4) q (capFilledPositiveDeck x d n (u y)) := by
    intro y hy
    rw [hu y hy, ← hpost y (interior_subset hy.1.1)]
    exact hreadg y (interior_subset hy.1.1) hy.2
  rw [ha p U hU f hf' hsrc hread z hzK hzU,
    hb q V hV g hg' hsrcg hreadg z hzK hzV]
  exact actual_open_source_positiveDeck x d n hn m k omega p q S hS u f g
    (hf'.mono (fun _ hy => hy.1.2)) (hg'.mono (fun _ hy => hy.2))
    hp hq hfp hgq z hzS

theorem simplexIntegral_positiveDeck_of_pointwise
    (k : ℕ)
    (s t : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋k⦌))
    (hs : letI := capFilledChartedSpace x d n hn;
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k⦌) s)
    (ht : letI := capFilledChartedSpace x d n hn;
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k⦌) t)
    (hpost : ∀ (y : IF01.Coordinates k) (hy : y ∈ IF01.coordinateSimplex k),
      (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋k⦌) t)
        (affineSimplexPoint k y hy) = capFilledPositiveDeck x d n
          ((TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋k⦌) s)
            (affineSimplexPoint k y hy)))
    (omega : SC01.OmegaF x d n hn k) :
    simplexIntegral x d n hn k s hs (positiveFilledPullback x d n hn k omega) =
      simplexIntegral x d n hn k t ht omega := by
  apply coefficientIntegral_congr
  have he := actualAffineReadback_positiveDeck_interior x d n hn k k s t hs ht hpost omega
    _ _ (simplexCoefficient_readback x d n hn k k s hs (positiveFilledPullback x d n hn k omega))
    (simplexCoefficient_readback x d n hn k k t ht omega)
  have ha := (simplexCoefficient_smooth x d n hn k k s hs
    (positiveFilledPullback x d n hn k omega)).continuousOn
  have hb := (simplexCoefficient_smooth x d n hn k k t ht omega).continuousOn
  intro z hz
  exact affine_closed_continuous_gluing k univ univ isOpen_univ isOpen_univ _ _
    (ha.mono inter_subset_left) (hb.mono inter_subset_left)
    (fun y hy _ _ => he hy) z hz (mem_univ _) (mem_univ _)

#print axioms actual_open_source_positiveDeck
#print axioms actualAffineReadback_positiveDeck_interior
#print axioms simplexIntegral_positiveDeck_of_pointwise
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
