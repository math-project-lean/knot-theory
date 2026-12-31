import KnotHolonomy.Unknotting.KnotType
import Mathlib.Geometry.Manifold.Immersion

/-!
# Smooth boundary clocks for representatives with the same image

Unique preimages give an equivalence. Topological embeddings give continuity,
and the immersion factorization theorem gives smoothness in both directions.
The resulting diffeomorphism need not preserve orientation.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

open scoped Manifold ContDiff

namespace KnotHolonomy.ProofExecution20261021.Task0304SameImageBoundaryReparametrization

open KnotHolonomy.Unknotting.KnotType

/-- Equal representative images determine a smooth boundary reparametrization. -/
theorem representative_reparametrization_of_range_eq
    (K L : KnotHolonomy.Unknotting.KnotType.Representative)
    (h : Set.range K = Set.range L) :
    ∃ e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle, ∀ z : Circle, L (e z) = K z := by
  have hKL (z : Circle) : ∃ w : Circle, L w = K z := by
    have hz : K z ∈ Set.range K := ⟨z, rfl⟩
    rw [h] at hz
    exact hz
  have hLK (z : Circle) : ∃ w : Circle, K w = L z := by
    have hz : L z ∈ Set.range L := ⟨z, rfl⟩
    rw [← h] at hz
    exact hz
  let f : Circle → Circle := fun z => Classical.choose (hKL z)
  let g : Circle → Circle := fun z => Classical.choose (hLK z)
  have hf (z : Circle) : L (f z) = K z := Classical.choose_spec (hKL z)
  have hg (z : Circle) : K (g z) = L z := Classical.choose_spec (hLK z)
  have hgf (z : Circle) : g (f z) = z := by
    apply K.isEmbedding.injective
    exact (hg (f z)).trans (hf z)
  have hfg (z : Circle) : f (g z) = z := by
    apply L.isEmbedding.injective
    exact (hf (g z)).trans (hg z)
  let e0 : Circle ≃ Circle :=
    { toFun := f
      invFun := g
      left_inv := hgf
      right_inv := hfg }
  have hLf : (L : Circle → S3) ∘ (e0 : Circle → Circle) =
      (K : Circle → S3) := by
    funext z
    exact hf z
  have hKg : (K : Circle → S3) ∘ (e0.symm : Circle → Circle) =
      (L : Circle → S3) := by
    funext z
    exact hg z
  have hcLf : Continuous ((L : Circle → S3) ∘ (e0 : Circle → Circle)) := by
    rw [hLf]
    exact K.contMDiff.continuous
  have hcKg : Continuous ((K : Circle → S3) ∘ (e0.symm : Circle → Circle)) := by
    rw [hKg]
    exact L.contMDiff.continuous
  have hcf : Continuous (e0 : Circle → Circle) :=
    L.isEmbedding.continuous_iff.mpr hcLf
  have hcg : Continuous (e0.symm : Circle → Circle) :=
    K.isEmbedding.continuous_iff.mpr hcKg
  have hdf : ContMDiff (𝓡 1) (𝓡 1) ∞ (e0 : Circle → Circle) := by
    apply (ContMDiff.iff_comp_isImmersion L.isImmersion).mpr
    refine ⟨hcf, ?_⟩
    rw [hLf]
    exact K.contMDiff
  have hdg : ContMDiff (𝓡 1) (𝓡 1) ∞ (e0.symm : Circle → Circle) := by
    apply (ContMDiff.iff_comp_isImmersion K.isImmersion).mpr
    refine ⟨hcg, ?_⟩
    rw [hKg]
    exact L.contMDiff
  let e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
    { toEquiv := e0
      contMDiff_toFun := hdf
      contMDiff_invFun := hdg }
  refine ⟨e, ?_⟩
  intro z
  exact hf z

end KnotHolonomy.ProofExecution20261021.Task0304SameImageBoundaryReparametrization
