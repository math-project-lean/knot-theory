import P026TrivialityBundleProjection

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

universe u v w z
variable {d : ℕ} {M : Type u}
  [TopologicalSpace M] [ChartedSpace (Model d) M] [IsManifold (𝓡 d) ∞ M] [T2Space M]
  (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type w} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 d)]
variable {n : ℕ} {X : Type z} [TopologicalSpace X]

/-- Continuity of an embedded original-fibre field implies continuity in
the actual bundle topology. The proof recovers its actual local coordinates
with the proved Gram inverse. -/
theorem originalSectionEmbedding_reflects_continuity
    (hNorm : ContMDiff ((𝓡 d).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun p : TotalSpace F V => ‖p.2‖ ^ 2))
    (S : Fin n → (x : M) → V x)
    (hS : ∀ i, SmoothOriginalSection (d := d) F (S i))
    (f : X → M) (hf : Continuous f)
    (hspan : ∀ x, Submodule.span ℝ (range (fun i => S i (f x))) = ⊤)
    (σ : (x : X) → V (f x))
    (hσ : Continuous (fun x => originalSectionEmbedding S (f x) (σ x))) :
    Continuous (fun x => (⟨f x, σ x⟩ : TotalSpace F V)) := by
  apply continuous_iff_continuousAt.mpr
  intro x₀
  obtain ⟨T, hT, hcoord⟩ := exists_globalBundleConstants (n := d) F (V := V) (f x₀)
    (Module.finBasis ℝ F)
  have hxcoord := mem_of_mem_nhds hcoord
  have hmatrix := sectionEmbeddingMatrix_continuous F hNorm S hS T hT
  have hinj := sectionEmbeddingMatrix_injective F S T (f x₀) (f x₀)
    hxcoord.1 hxcoord.2 (hspan x₀)
  have hleft := gramLeftInverse_continuousAt (sectionEmbeddingMatrix F S T)
    hmatrix.continuousAt hinj
  have hcoords : ContinuousAt (fun x =>
      gramLeftInverse (sectionEmbeddingMatrix F S T (f x))
        (originalSectionEmbedding S (f x) (σ x))) x₀ :=
    (hleft.comp hf.continuousAt).clm_apply hσ.continuousAt
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hf.continuousAt, ?_⟩
  apply hcoords.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.tendsto.eventually hcoord] with x hx
  have hi := sectionEmbeddingMatrix_injective F S T (f x₀) (f x)
    hx.1 hx.2 (hspan x)
  let e := (trivializationAt F V (f x₀)).continuousLinearEquivAt ℝ (f x) hx.1
  have he : sectionEmbeddingMatrix F S T (f x) (e (σ x)) =
      originalSectionEmbedding S (f x) (σ x) := by
    rw [sectionEmbeddingMatrix_eq_coordinates F S T (f x₀) (f x) hx.1 hx.2]
    change originalSectionEmbedding S (f x) (e.symm (e (σ x))) = _
    rw [e.symm_apply_apply]
  have hr := gramLeftInverse_apply (sectionEmbeddingMatrix F S T (f x)) hi (e (σ x))
  rw [he] at hr
  exact hr.symm

#print axioms originalSectionEmbedding_reflects_continuity
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
