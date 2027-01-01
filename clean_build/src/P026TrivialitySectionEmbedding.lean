import P026TrivialityInnerEmbedding
import P026NativeRoute2FiniteGenerators

/-! Finite generating sections define one intrinsic finite-dimensional
embedding of the original bundle. The projection's continuity is proved in
actual local bundle coordinates, using the given smooth fibre norm. -/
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

abbrev SmoothOriginalSection (σ : (x : M) → V x) : Prop :=
  ContMDiff (𝓡 d) ((𝓡 d).prod 𝓘(ℝ, F)) ∞
    (fun x => (⟨x, σ x⟩ : TotalSpace F V))

omit [IsManifold (𝓡 d) ∞ M] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V (𝓡 d)] in
theorem originalSection_inner_smooth
    (hNorm : ContMDiff ((𝓡 d).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun p : TotalSpace F V => ‖p.2‖ ^ 2))
    (σ τ : (x : M) → V x)
    (hσ : SmoothOriginalSection (d := d) F σ) (hτ : SmoothOriginalSection (d := d) F τ) :
    ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (fun x => inner ℝ (σ x) (τ x)) := by
  have he : (fun x => inner ℝ (σ x) (τ x)) =
      (fun x => (‖σ x + τ x‖ ^ 2 - ‖σ x‖ ^ 2 - ‖τ x‖ ^ 2) / 2) := by
    funext x
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
    simp only [pow_two]
  rw [he]
  exact (((hNorm.comp (hσ.add_section hτ)).sub (hNorm.comp hσ)).sub
    (hNorm.comp hτ)).div_const 2

variable {n : ℕ}

def originalSectionEmbedding (S : Fin n → (x : M) → V x) (x : M) :
    V x →L[ℝ] EuclideanSpace ℝ (Fin n) := innerFamilyEmbedding (fun i => S i x)

def originalSectionProjection (S : Fin n → (x : M) → V x) (x : M) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  innerFamilyProjection (fun i => S i x)

omit [TopologicalSpace M] [T2Space M] in
theorem originalSectionEmbedding_injective (S : Fin n → (x : M) → V x) (x : M)
    (hS : Submodule.span ℝ (range (fun i => S i x)) = ⊤) :
    Injective (originalSectionEmbedding S x) := innerFamilyEmbedding_injective _ hS

omit [IsManifold (𝓡 d) ∞ M] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V (𝓡 d)] in
theorem originalSectionEmbedding_section_continuous
    (hNorm : ContMDiff ((𝓡 d).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun p : TotalSpace F V => ‖p.2‖ ^ 2))
    (S : Fin n → (x : M) → V x) (hS : ∀ i, SmoothOriginalSection (d := d) F (S i))
    (σ : (x : M) → V x) (hσ : SmoothOriginalSection (d := d) F σ) :
    Continuous (fun x => originalSectionEmbedding S x (σ x)) := by
  change Continuous (fun x => WithLp.toLp 2 (fun i => inner ℝ (S i x) (σ x)))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
  apply continuous_pi
  intro i
  exact (originalSection_inner_smooth F hNorm (S i) σ (hS i) hσ).continuous

/-- Matrix in a finite global test frame. The test frame need only be a basis
near the point at which continuity is being checked. -/
def sectionEmbeddingMatrix (S : Fin n → (x : M) → V x)
    (T : Fin (Module.finrank ℝ F) → (x : M) → V x) (x : M) :
    F →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((Module.finBasis ℝ F).constr ℝ
    (fun j => originalSectionEmbedding S x (T j x))).toContinuousLinearMap

omit [IsManifold (𝓡 d) ∞ M] [T2Space M] [ContMDiffVectorBundle ∞ F V (𝓡 d)] in
theorem sectionEmbeddingMatrix_continuous
    (hNorm : ContMDiff ((𝓡 d).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun p : TotalSpace F V => ‖p.2‖ ^ 2))
    (S : Fin n → (x : M) → V x) (hS : ∀ i, SmoothOriginalSection (d := d) F (S i))
    (T : Fin (Module.finrank ℝ F) → (x : M) → V x)
    (hT : ∀ j, SmoothOriginalSection (d := d) F (T j)) :
    Continuous (sectionEmbeddingMatrix F S T) := by
  apply continuous_clm_apply.mpr
  intro v
  change Continuous (fun x => ((Module.finBasis ℝ F).constr ℝ
    (fun j => originalSectionEmbedding S x (T j x))) v)
  simp only [Module.Basis.constr_apply, Finsupp.sum]
  apply continuous_finsetSum
  intro j _
  exact (continuous_const (y := (Module.finBasis ℝ F).repr v j)).smul
    (originalSectionEmbedding_section_continuous F hNorm S hS (T j) (hT j))

omit [T2Space M] in
theorem sectionEmbeddingMatrix_eq_coordinates
    (S : Fin n → (x : M) → V x)
    (T : Fin (Module.finrank ℝ F) → (x : M) → V x)
    (q x : M) (hx : x ∈ (trivializationAt F V q).baseSet)
    (hT : ∀ j, (trivializationAt F V q ⟨x, T j x⟩).2 = (Module.finBasis ℝ F) j) :
    sectionEmbeddingMatrix F S T x =
      (originalSectionEmbedding S x).comp
        ((trivializationAt F V q).continuousLinearEquivAt ℝ x hx).symm.toContinuousLinearMap := by
  apply ContinuousLinearMap.coe_injective
  apply (Module.finBasis ℝ F).ext
  intro j
  change ((Module.finBasis ℝ F).constr ℝ
    (fun k => originalSectionEmbedding S x (T k x))) ((Module.finBasis ℝ F) j) = _
  rw [Module.Basis.constr_basis]
  apply congrArg (originalSectionEmbedding S x)
  apply ((trivializationAt F V q).continuousLinearEquivAt ℝ x hx).injective
  exact (hT j).trans
    (((trivializationAt F V q).continuousLinearEquivAt ℝ x hx).apply_symm_apply
      ((Module.finBasis ℝ F) j)).symm

#print axioms originalSection_inner_smooth
#print axioms sectionEmbeddingMatrix_continuous
#print axioms sectionEmbeddingMatrix_eq_coordinates
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
