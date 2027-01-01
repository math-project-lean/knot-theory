import SC22SimplexFaces

/-! Naturality of the original local-only SC22 simplex coefficient under
an actual smooth affine parameter map, with literal simplex point readback. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Filter Manifold Convexity CategoryTheory
open scoped ContDiff Manifold Simplicial Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem actualAffineReadback_natural (m r k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋m⦌))
    (hs : letI := capFilledChartedSpace x d n hn
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋m⦌) s)
    (t : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋r⦌))
    (q : IF01.Coordinates r → IF01.Coordinates m)
    (hq : ContDiff ℝ ∞ q)
    (hqmem : MapsTo q (IF01.coordinateSimplex r) (IF01.coordinateSimplex m))
    (L : IF01.Coordinates r → IF01.Coordinates r →L[ℝ] IF01.Coordinates m)
    (hL : ∀ z, HasFDerivAt q (L z) z)
    (hpoint : ∀ z (hz : z ∈ IF01.coordinateSimplex r),
      (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋r⦌) t)
        (affineSimplexPoint r z hz) =
      (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋m⦌) s)
        (affineSimplexPoint m (q z) (hqmem hz)))
    (omega : SC01.OmegaF x d n hn k)
    (a : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ)
    (b : IF01.Coordinates r → (IF01.Coordinates r) [⋀^Fin k]→L[ℝ] ℂ)
    (ha : ActualAffineReadback x d n hn m k s omega a)
    (hb : ActualAffineReadback x d n hn r k t omega b) :
    EqOn b (fun z => (a (q z)).compContinuousLinearMap (L z))
      (IF01.coordinateSimplex r) := by
  letI := capFilledChartedSpace x d n hn
  intro z hz
  have hqz := hqmem hz
  obtain ⟨p,U,hU,hqzU,f,hf,hsrc,hread⟩ :=
    actual_local_affine_extension x d n hn m s hs (q z) hqz
  have hf' : ContDiffOn ℝ ∞ f U := fun y hy => (hf y hy).contDiffWithinAt
  let V := q ⁻¹' U
  have hV : IsOpen V := hU.preimage hq.continuous
  have hg : ContDiffOn ℝ ∞ (f ∘ q) V :=
    hf'.comp hq.contDiffOn (fun _ hy => hy)
  have hsrc' : ∀ y (hy : y ∈ IF01.coordinateSimplex r), y ∈ V →
      (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋r⦌) t)
        (affineSimplexPoint r y hy) ∈ (extChartAt (𝓡∂4) p).source := by
    intro y hy hyV
    rw [hpoint]
    exact hsrc (q y) (hqmem hy) hyV
  have hread' : ∀ y (hy : y ∈ IF01.coordinateSimplex r), y ∈ V →
      (f ∘ q) y = extChartAt (𝓡∂4) p
        ((TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋r⦌) t)
          (affineSimplexPoint r y hy)) := by
    intro y hy hyV
    rw [hpoint]
    exact hread (q y) (hqmem hy) hyV
  have hderiv : fderiv ℝ (f ∘ q) z = (fderiv ℝ f (q z)).comp (L z) :=
    (((hf (q z) hqzU).differentiableAt (by simp)).hasFDerivAt.comp z (hL z)).fderiv
  rw [hb p V hV (f ∘ q) hg hsrc' hread' z hz hqzU]
  dsimp only
  rw [ha p U hU f hf' hsrc hread (q z) hqz hqzU, hderiv]
  rfl

theorem simplexCoefficient_natural (m r k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋m⦌))
    (hs : letI := capFilledChartedSpace x d n hn
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋m⦌) s)
    (t : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋r⦌))
    (ht : letI := capFilledChartedSpace x d n hn
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋r⦌) t)
    (q : IF01.Coordinates r → IF01.Coordinates m)
    (hq : ContDiff ℝ ∞ q)
    (hqmem : MapsTo q (IF01.coordinateSimplex r) (IF01.coordinateSimplex m))
    (L : IF01.Coordinates r → IF01.Coordinates r →L[ℝ] IF01.Coordinates m)
    (hL : ∀ z, HasFDerivAt q (L z) z)
    (hpoint : ∀ z (hz : z ∈ IF01.coordinateSimplex r),
      (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋r⦌) t)
        (affineSimplexPoint r z hz) =
      (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋m⦌) s)
        (affineSimplexPoint m (q z) (hqmem hz)))
    (omega : SC01.OmegaF x d n hn k) :
    EqOn (simplexCoefficient x d n hn r k t ht omega)
      (fun z => (simplexCoefficient x d n hn m k s hs omega (q z)).compContinuousLinearMap
        (L z)) (IF01.coordinateSimplex r) :=
  actualAffineReadback_natural x d n hn m r k s hs t q hq hqmem L hL hpoint omega _ _
    (simplexCoefficient_readback x d n hn m k s hs omega)
    (simplexCoefficient_readback x d n hn r k t ht omega)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
