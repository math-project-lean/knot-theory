import SC22SimplexIntegral

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold Convexity CategoryTheory MeasureTheory
open scoped ContDiff Manifold Simplicial Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

theorem affineSimplexPoint_coface (k : ℕ) (i : Fin (k+2))
    (u : IF01.Coordinates k) (hu : u ∈ IF01.coordinateSimplex k) :
    StdSimplex.map (SimplexCategory.δ i) (affineSimplexPoint k u hu) =
      affineSimplexPoint (k+1) (IF03.coordinateFace k i u)
        (IF03.coordinateFace_mem k i hu) := by
  apply StdSimplex.ext
  ext j
  rw [StdSimplex.weights_map]
  change (Finsupp.mapDomain i.succAbove (affineSimplexPoint k u hu).weights) j =
    IF03.toBarycentric (k+1) (IF03.coordinateFace k i u) j
  rw [coordinateFace_toBarycentric]
  rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨a,h⟩
  · subst j
    rw [Finsupp.mapDomain_of_notMem_range _ i]
    · simp
    · rintro ⟨a,ha⟩
      exact Fin.succAbove_ne i a ha
  · subst j
    rw [Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective]
    simp [IF03.affineFace]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

def simplexFace (k : ℕ) (i : Fin (k+2))
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋k+1⦌)) :=
  (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).map (SimplexCategory.δ i).op s

theorem simplexFace_point (k : ℕ) (i : Fin (k+2))
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋k+1⦌))
    (u : IF01.Coordinates k) (hu : u ∈ IF01.coordinateSimplex k) :
    (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋k⦌)
      (simplexFace x d n k i s)) (affineSimplexPoint k u hu) =
    (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋k+1⦌) s)
      (affineSimplexPoint (k+1) (IF03.coordinateFace k i u)
        (IF03.coordinateFace_mem k i hu)) := by
  unfold simplexFace
  rw [TopCat.toSSetObjEquiv_naturality_apply]
  rw [affineSimplexPoint_coface]

theorem simplexFace_smooth (k : ℕ) (i : Fin (k+2))
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋k+1⦌))
    (hs : letI := capFilledChartedSpace x d n hn;
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k+1⦌) s) :
    letI := capFilledChartedSpace x d n hn;
    SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k⦌)
      (simplexFace x d n k i s) := by
  let := capFilledChartedSpace x d n hn
  exact (SC20Actual.smoothSingularSubcomplex (Y := SC01.Filled x d n) (𝓡∂4)).map
    (SimplexCategory.δ i).op hs

/-- Independently chosen face pullbacks equal the literal IF03 face pullback.
This uses the parent local extension composed with the actual affine face. -/
theorem actualAffineReadback_face (k r : ℕ) (i : Fin (k+2))
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋k+1⦌))
    (hs : letI := capFilledChartedSpace x d n hn;
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k+1⦌) s)
    (omega : SC01.OmegaF x d n hn r)
    (a : IF01.Coordinates (k+1) → (IF01.Coordinates (k+1)) [⋀^Fin r]→L[ℝ] ℂ)
    (b : IF01.Coordinates k → (IF01.Coordinates k) [⋀^Fin r]→L[ℝ] ℂ)
    (ha : ActualAffineReadback x d n hn (k+1) r s omega a)
    (hb : ActualAffineReadback x d n hn k r (simplexFace x d n k i s) omega b) :
    EqOn b (coordinateFacePullback k r i a) (IF01.coordinateSimplex k) := by
  let := capFilledChartedSpace x d n hn
  intro z hz
  let q := IF03.coordinateFace k i
  have hqz : q z ∈ IF01.coordinateSimplex (k+1) := IF03.coordinateFace_mem k i hz
  obtain ⟨p,U,hU,hqzU,f,hf,hsrc,hread⟩ :=
    actual_local_affine_extension x d n hn (k+1) s hs (q z) hqz
  have hf' : ContDiffOn ℝ ∞ f U := fun y hy => (hf y hy).contDiffWithinAt
  let V := q ⁻¹' U
  have hV : IsOpen V := hU.preimage (coordinateFace_contDiff k i).continuous
  have hg : ContDiffOn ℝ ∞ (f ∘ q) V :=
    hf'.comp (coordinateFace_contDiff k i).contDiffOn (fun _ hy => hy)
  have hsrc' : ∀ y (hy : y ∈ IF01.coordinateSimplex k), y ∈ V →
      (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋k⦌)
        (simplexFace x d n k i s)) (affineSimplexPoint k y hy) ∈
        (extChartAt (𝓡∂4) p).source := by
    intro y hy hyV
    rw [simplexFace_point]
    exact hsrc (q y) (IF03.coordinateFace_mem k i hy) hyV
  have hread' : ∀ y (hy : y ∈ IF01.coordinateSimplex k), y ∈ V →
      (f ∘ q) y = extChartAt (𝓡∂4) p
      ((TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋k⦌)
        (simplexFace x d n k i s)) (affineSimplexPoint k y hy)) := by
    intro y hy hyV
    rw [simplexFace_point]
    exact hread (q y) (IF03.coordinateFace_mem k i hy) hyV
  have hderiv : fderiv ℝ (f ∘ q) z =
      (fderiv ℝ f (q z)).comp (IF03.coordinateFaceDerivative k i) :=
    (((hf (q z) hqzU).differentiableAt (by simp)).hasFDerivAt.comp z
      (IF03.coordinateFace_hasFDerivAt k i z)).fderiv
  rw [hb p V hV (f ∘ q) hg hsrc' hread' z hz hqzU]
  unfold coordinateFacePullback
  rw [ha p U hU f hf' hsrc hread (q z) hqz hqzU, hderiv]
  rfl

theorem simplexIntegral_face_readback (k : ℕ) (i : Fin (k+2))
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋k+1⦌))
    (hs : letI := capFilledChartedSpace x d n hn;
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k+1⦌) s)
    (omega : SC01.OmegaF x d n hn k)
    (a : IF01.Coordinates (k+1) → (IF01.Coordinates (k+1)) [⋀^Fin k]→L[ℝ] ℂ)
    (ha : ActualAffineReadback x d n hn (k+1) k s omega a) :
    simplexIntegral x d n hn k (simplexFace x d n k i s)
      (simplexFace_smooth x d n hn k i s hs) omega =
      coefficientIntegral k (coordinateFacePullback k k i a) := by
  apply coefficientIntegral_congr
  exact actualAffineReadback_face x d n hn k k i s hs omega a _ ha
    (simplexCoefficient_readback x d n hn k k (simplexFace x d n k i s)
      (simplexFace_smooth x d n hn k i s hs) omega)

theorem simplexIntegral_stokes (k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋k+1⦌))
    (hs : letI := capFilledChartedSpace x d n hn;
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k+1⦌) s)
    (omega : SC01.OmegaF x d n hn k) :
    simplexIntegral x d n hn (k+1) s hs (SC01.dFilled x d n hn k omega) =
      ∑ i : Fin (k+2), IF03.faceSign i.val •
        simplexIntegral x d n hn k (simplexFace x d n k i s)
          (simplexFace_smooth x d n hn k i s hs) omega := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  obtain ⟨a,b,ha,hb,ra,rb,hstokes⟩ := actual_local_only_stokes_limit x d n hn k s hs omega
  calc
    _ = coefficientIntegral (k+1) b :=
      simplexIntegral_readback x d n hn (k+1) s hs (SC01.dFilled x d n hn k omega) b rb
    _ = IF03.boundaryIntegral k a := hstokes
    _ = ∑ i : Fin (k+2), IF03.faceSign i.val •
        coefficientIntegral k (coordinateFacePullback k k i a) := original_boundaryIntegral_eq k a
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [simplexIntegral_face_readback x d n hn k i s hs omega a ra]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
