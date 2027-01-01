import P029BoundaryAnalyticSimplex
import SC22SimplexFaces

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
variable (M : Type) [TopologicalSpace M] [ChartedSpace (Fin 3 → ℝ) M] [IsManifold (𝓘(ℝ,Fin 3 → ℝ)) ∞ M]

def simplexFace (k : ℕ) (i : Fin (k+2))
    (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋k+1⦌)) :=
  (TopCat.toSSet.obj (TopCat.of (M))).map (SimplexCategory.δ i).op s

theorem simplexFace_point (k : ℕ) (i : Fin (k+2))
    (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋k+1⦌))
    (u : IF01.Coordinates k) (hu : u ∈ IF01.coordinateSimplex k) :
    (TopCat.toSSetObjEquiv (TopCat.of (M)) (Opposite.op ⦋k⦌)
      (simplexFace M k i s)) (affineSimplexPoint k u hu) =
    (TopCat.toSSetObjEquiv (TopCat.of (M)) (Opposite.op ⦋k+1⦌) s)
      (affineSimplexPoint (k+1) (IF03.coordinateFace k i u)
        (IF03.coordinateFace_mem k i hu)) := by
  unfold simplexFace
  rw [TopCat.toSSetObjEquiv_naturality_apply]
  rw [affineSimplexPoint_coface]

theorem simplexFace_smooth (k : ℕ) (i : Fin (k+2))
    (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋k+1⦌))
    (hs : SC20Actual.hasSmoothNeighborhood (𝓘(ℝ,Fin 3 → ℝ)) (Opposite.op ⦋k+1⦌) s) :
    SC20Actual.hasSmoothNeighborhood (𝓘(ℝ,Fin 3 → ℝ)) (Opposite.op ⦋k⦌)
      (simplexFace M k i s) := by

  exact (SC20Actual.smoothSingularSubcomplex (Y := M) (𝓘(ℝ,Fin 3 → ℝ))).map
    (SimplexCategory.δ i).op hs

/-- Independently chosen face pullbacks equal the literal IF03 face pullback.
This uses the parent local extension composed with the actual affine face. -/
theorem actualAffineReadback_face (k r : ℕ) (i : Fin (k+2))
    (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋k+1⦌))
    (hs : SC20Actual.hasSmoothNeighborhood (𝓘(ℝ,Fin 3 → ℝ)) (Opposite.op ⦋k+1⦌) s)
    (omega : SC01.NativeSmooth (M := M) (𝓘(ℝ,Fin 3 → ℝ)) r)
    (a : IF01.Coordinates (k+1) → (IF01.Coordinates (k+1)) [⋀^Fin r]→L[ℝ] ℂ)
    (b : IF01.Coordinates k → (IF01.Coordinates k) [⋀^Fin r]→L[ℝ] ℂ)
    (ha : ActualAffineReadback M (k+1) r s omega a)
    (hb : ActualAffineReadback M k r (simplexFace M k i s) omega b) :
    EqOn b (coordinateFacePullback k r i a) (IF01.coordinateSimplex k) := by

  intro z hz
  let q := IF03.coordinateFace k i
  have hqz : q z ∈ IF01.coordinateSimplex (k+1) := IF03.coordinateFace_mem k i hz
  obtain ⟨p,U,hU,hqzU,f,hf,hsrc,hread⟩ :=
    actual_local_affine_extension M (k+1) s hs (q z) hqz
  have hf' : ContDiffOn ℝ ∞ f U := fun y hy => (hf y hy).contDiffWithinAt
  let V := q ⁻¹' U
  have hV : IsOpen V := hU.preimage (coordinateFace_contDiff k i).continuous
  have hg : ContDiffOn ℝ ∞ (f ∘ q) V :=
    hf'.comp (coordinateFace_contDiff k i).contDiffOn (fun _ hy => hy)
  have hsrc' : ∀ y (hy : y ∈ IF01.coordinateSimplex k), y ∈ V →
      (TopCat.toSSetObjEquiv (TopCat.of (M)) (Opposite.op ⦋k⦌)
        (simplexFace M k i s)) (affineSimplexPoint k y hy) ∈
        (extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p).source := by
    intro y hy hyV
    rw [simplexFace_point]
    exact hsrc (q y) (IF03.coordinateFace_mem k i hy) hyV
  have hread' : ∀ y (hy : y ∈ IF01.coordinateSimplex k), y ∈ V →
      (f ∘ q) y = extChartAt (𝓘(ℝ,Fin 3 → ℝ)) p
      ((TopCat.toSSetObjEquiv (TopCat.of (M)) (Opposite.op ⦋k⦌)
        (simplexFace M k i s)) (affineSimplexPoint k y hy)) := by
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
    (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋k+1⦌))
    (hs : SC20Actual.hasSmoothNeighborhood (𝓘(ℝ,Fin 3 → ℝ)) (Opposite.op ⦋k+1⦌) s)
    (omega : SC01.NativeSmooth (M := M) (𝓘(ℝ,Fin 3 → ℝ)) k)
    (a : IF01.Coordinates (k+1) → (IF01.Coordinates (k+1)) [⋀^Fin k]→L[ℝ] ℂ)
    (ha : ActualAffineReadback M (k+1) k s omega a) :
    simplexIntegral M k (simplexFace M k i s)
      (simplexFace_smooth M k i s hs) omega =
      coefficientIntegral k (coordinateFacePullback k k i a) := by
  apply coefficientIntegral_congr
  exact actualAffineReadback_face M k k i s hs omega a _ ha
    (simplexCoefficient_readback M k k (simplexFace M k i s)
      (simplexFace_smooth M k i s hs) omega)

theorem simplexIntegral_stokes (k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋k+1⦌))
    (hs : SC20Actual.hasSmoothNeighborhood (𝓘(ℝ,Fin 3 → ℝ)) (Opposite.op ⦋k+1⦌) s)
    (omega : SC01.NativeSmooth (M := M) (𝓘(ℝ,Fin 3 → ℝ)) k) :
    simplexIntegral M (k+1) s hs (SC01.nativeD (M := M) (𝓘(ℝ,Fin 3 → ℝ)) k omega) =
      ∑ i : Fin (k+2), IF03.faceSign i.val •
        simplexIntegral M k (simplexFace M k i s)
          (simplexFace_smooth M k i s hs) omega := by

  obtain ⟨a,b,ha,hb,ra,rb,hstokes⟩ := actual_local_only_stokes_limit M k s hs omega
  calc
    _ = coefficientIntegral (k+1) b :=
      simplexIntegral_readback M (k+1) s hs (SC01.nativeD (M := M) (𝓘(ℝ,Fin 3 → ℝ)) k omega) b rb
    _ = IF03.boundaryIntegral k a := hstokes
    _ = ∑ i : Fin (k+2), IF03.faceSign i.val •
        coefficientIntegral k (coordinateFacePullback k k i a) := original_boundaryIntegral_eq k a
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [simplexIntegral_face_readback M k i s hs omega a ra]


end OriginalProof0

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029BoundaryAnalytic
