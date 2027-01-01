import P026TrivialitySectionEmbedding
import P026TrivialityGramLocal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality

universe u v w
variable {d : ℕ} {M : Type u}
  [TopologicalSpace M] [ChartedSpace (Model d) M] [IsManifold (𝓡 d) ∞ M] [T2Space M]
  (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type w} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 d)]
variable {n : ℕ}

omit [T2Space M] in
theorem sectionEmbeddingMatrix_injective
    (S : Fin n → (x : M) → V x)
    (T : Fin (Module.finrank ℝ F) → (x : M) → V x)
    (q x : M) (hx : x ∈ (trivializationAt F V q).baseSet)
    (hT : ∀ j, (trivializationAt F V q ⟨x, T j x⟩).2 = (Module.finBasis ℝ F) j)
    (hspan : Submodule.span ℝ (range (fun i => S i x)) = ⊤) :
    Injective (sectionEmbeddingMatrix F S T x) := by
  rw [sectionEmbeddingMatrix_eq_coordinates F S T q x hx hT]
  exact (originalSectionEmbedding_injective S x hspan).comp
    ((trivializationAt F V q).continuousLinearEquivAt ℝ x hx).symm.injective

omit [T2Space M] in
theorem sectionEmbeddingMatrix_projection
    (S : Fin n → (x : M) → V x)
    (T : Fin (Module.finrank ℝ F) → (x : M) → V x)
    (q x : M) (hx : x ∈ (trivializationAt F V q).baseSet)
    (hT : ∀ j, (trivializationAt F V q ⟨x, T j x⟩).2 = (Module.finBasis ℝ F) j)
    (hspan : Submodule.span ℝ (range (fun i => S i x)) = ⊤) :
    originalSectionProjection S x = gramProjection (sectionEmbeddingMatrix F S T x) := by
  rw [gramProjection_eq_starProjection _
    (sectionEmbeddingMatrix_injective F S T q x hx hT hspan)]
  have hrange : (sectionEmbeddingMatrix F S T x).range =
      (originalSectionEmbedding S x).range := by
    rw [sectionEmbeddingMatrix_eq_coordinates F S T q x hx hT]
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨((trivializationAt F V q).continuousLinearEquivAt ℝ x hx).symm a, rfl⟩
    · rintro ⟨a, rfl⟩
      refine ⟨((trivializationAt F V q).continuousLinearEquivAt ℝ x hx) a, ?_⟩
      change originalSectionEmbedding S x
        (((trivializationAt F V q).continuousLinearEquivAt ℝ x hx).symm
          (((trivializationAt F V q).continuousLinearEquivAt ℝ x hx) a)) = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
      rfl
  change (originalSectionEmbedding S x).range.starProjection = _
  exact congrArg (fun U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) => U.starProjection) hrange.symm

/-- The actual intrinsic fibre-range projection is continuous on any set
where the chosen smooth global sections span the original fibre. -/
theorem originalSectionProjection_continuousOn
    (hNorm : ContMDiff ((𝓡 d).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun p : TotalSpace F V => ‖p.2‖ ^ 2))
    (S : Fin n → (x : M) → V x)
    (hS : ∀ i, SmoothOriginalSection (d := d) F (S i))
    (K : Set M) (hspan : ∀ x ∈ K, Submodule.span ℝ (range (fun i => S i x)) = ⊤) :
    ContinuousOn (originalSectionProjection S) K := by
  intro q hq
  obtain ⟨T, hT, hcoord⟩ := exists_globalBundleConstants (n := d) F (V := V) q (Module.finBasis ℝ F)
  have hqcoord := mem_of_mem_nhds hcoord
  have hmatrix : Continuous (sectionEmbeddingMatrix F S T) :=
    sectionEmbeddingMatrix_continuous F hNorm S hS T hT
  have hinj : Injective (sectionEmbeddingMatrix F S T q) :=
    sectionEmbeddingMatrix_injective F S T q q hqcoord.1 hqcoord.2 (hspan q hq)
  have hc := gramProjection_continuousAt (sectionEmbeddingMatrix F S T)
    hmatrix.continuousAt hinj
  apply hc.continuousWithinAt.congr_of_eventuallyEq_of_mem _ hq
  filter_upwards [self_mem_nhdsWithin, hcoord.filter_mono nhdsWithin_le_nhds] with x hx hxcoord
  exact sectionEmbeddingMatrix_projection F S T q x hxcoord.1 hxcoord.2 (hspan x hx)

#print axioms originalSectionProjection_continuousOn
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
