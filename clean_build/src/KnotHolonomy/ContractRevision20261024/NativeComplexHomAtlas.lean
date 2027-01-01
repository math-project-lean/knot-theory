import KnotHolonomy.ContractRevision20261024.NativeComplexBundleRealStructure
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
Read the genuine Hom atlas and its coordinate changes without selecting a
new topology. The real coordinate change is the restriction of the actual
complex Hom coordinate change, on the unchanged overlap.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeComplexHomAtlas
open NativeComplexBundleRealStructure

variable {B : Type*} [TopologicalSpace B] {E₁ E₂ : B → Type*}
  [∀ b, NormedAddCommGroup (E₁ b)] [∀ b, NormedSpace ℂ (E₁ b)]
  [∀ b, NormedAddCommGroup (E₂ b)] [∀ b, NormedSpace ℂ (E₂ b)]
  [TopologicalSpace (TotalSpace ℂ E₁)] [TopologicalSpace (TotalSpace ℂ E₂)]
  [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁]
  [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂]

theorem hom_atlas_decomposition
    (e : Trivialization (ℂ →L[ℂ] ℂ)
      (TotalSpace.proj : TotalSpace (ℂ →L[ℂ] ℂ) (fun b => E₁ b →L[ℂ] E₂ b) → B))
    [MemTrivializationAtlas e] :
    ∃ (e₁ : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E₁ → B))
      (e₂ : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E₂ → B)),
      ∃ (h₁ : MemTrivializationAtlas e₁) (h₂ : MemTrivializationAtlas e₂),
      letI := h₁; letI := h₂;
      e = Trivialization.continuousLinearMap (RingHom.id ℂ) e₁ e₂ := by
  have h := MemTrivializationAtlas.out (e := e)
  rcases h with ⟨e₀, ⟨e₁, e₂, h₁, h₂, he₀⟩, he⟩
  subst e₀
  exact ⟨e₁, e₂, h₁, h₂, he⟩

theorem hom_real_coordChange_eq
    (e₁ e₁' : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E₁ → B))
    (e₂ e₂' : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E₂ → B))
    [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₁']
    [MemTrivializationAtlas e₂] [MemTrivializationAtlas e₂']
    (b : B) (hb : b ∈ (e₁.baseSet ∩ e₂.baseSet) ∩ (e₁'.baseSet ∩ e₂'.baseSet)) :
    ((Trivialization.continuousLinearMap (RingHom.id ℂ) e₁ e₂).coordChangeL ℝ
      (Trivialization.continuousLinearMap (RingHom.id ℂ) e₁' e₂') b).toContinuousLinearMap =
    (Pretrivialization.continuousLinearMapCoordChange (RingHom.id ℂ) e₁ e₁' e₂ e₂' b).restrictScalars ℝ := by
  apply ContinuousLinearMap.ext
  intro f
  change (Trivialization.continuousLinearMap (RingHom.id ℂ) e₁ e₂).coordChangeL ℝ
    (Trivialization.continuousLinearMap (RingHom.id ℂ) e₁' e₂') b f = _
  rw [Trivialization.coordChangeL_apply' (R := ℝ) _ _ hb]
  have hi : (Trivialization.continuousLinearMap (RingHom.id ℂ) e₁ e₂).toPartialHomeomorph.symm (b, f) =
      (⟨b, (Pretrivialization.continuousLinearMap (RingHom.id ℂ) e₁ e₂).symm b f⟩ :
        TotalSpace (ℂ →L[ℂ] ℂ) (fun p => E₁ p →L[ℂ] E₂ p)) := by
    rw [Pretrivialization.continuousLinearMap_symm_apply' (RingHom.id ℂ) e₁ e₂ hb.1 f]
    exact Pretrivialization.continuousLinearMap_symm_apply (RingHom.id ℂ) e₁ e₂ (b, f)
  exact (congrArg (fun p : TotalSpace (ℂ →L[ℂ] ℂ) (fun q => E₁ q →L[ℂ] E₂ q) =>
    ((Trivialization.continuousLinearMap (RingHom.id ℂ) e₁' e₂') p).2) hi).trans
      (Pretrivialization.continuousLinearMapCoordChange_apply
        (RingHom.id ℂ) e₁ e₁' e₂ e₂' b hb f).symm

end KnotHolonomy.ContractRevision20261024.NativeComplexHomAtlas
