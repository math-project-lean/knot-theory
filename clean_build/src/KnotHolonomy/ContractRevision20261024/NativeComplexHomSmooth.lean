import KnotHolonomy.ContractRevision20261024.NativeComplexHomAtlas
import KnotHolonomy.ContractRevision20261024.NativeComplexHomScalar

/-!
Construct real smoothness of the canonical complex Hom bundle of two
complex lines from their original real smooth atlases. All Hom charts and
the canonical Hom total-space topology are retained literally.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeComplexHomSmooth
open NativeComplexBundleRealStructure NativeComplexHomAtlas NativeComplexHomScalar

private theorem complex_multiplier_smooth :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
      (ContinuousLinearMap.lsmul ℝ ℂ (E := ℂ)) := by
  apply ContinuousLinearMap.contMDiff

private theorem hom_multiplier_smooth :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, (ℂ →L[ℂ] ℂ) →L[ℝ] (ℂ →L[ℂ] ℂ)) ∞
      (ContinuousLinearMap.lsmul ℝ ℂ (E := ℂ →L[ℂ] ℂ)) := by
  apply ContinuousLinearMap.contMDiff

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  [TopologicalSpace B] [ChartedSpace HB B]

section OneLine
variable {E : B → Type*} [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℂ (E b)]
  [∀ b, NormedSpace ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E IB]

theorem complex_coordChange_one_smooth
    (e e' : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E → B))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] :
    ContMDiffOn IB 𝓘(ℝ, ℂ) ∞ (fun b => e.coordChangeL ℂ e' b 1)
      (e.baseSet ∩ e'.baseSet) := by
  have h : ContMDiffOn IB 𝓘(ℝ, ℂ) ∞
      (fun b => e.coordChangeL ℝ e' b 1) (e.baseSet ∩ e'.baseSet) :=
    (contMDiffOn_coordChangeL (IB := IB) e e').clm_apply contMDiffOn_const
  apply h.congr
  intro b hb
  exact congrArg (fun f : ℂ →L[ℝ] ℂ => f 1) (coordChangeL_restrict e e' b)
end OneLine

variable {E₁ E₂ : B → Type*}
  [∀ b, NormedAddCommGroup (E₁ b)] [∀ b, NormedSpace ℂ (E₁ b)]
  [∀ b, NormedSpace ℝ (E₁ b)] [∀ b, IsScalarTower ℝ ℂ (E₁ b)]
  [∀ b, NormedAddCommGroup (E₂ b)] [∀ b, NormedSpace ℂ (E₂ b)]
  [∀ b, NormedSpace ℝ (E₂ b)] [∀ b, IsScalarTower ℝ ℂ (E₂ b)]
  [TopologicalSpace (TotalSpace ℂ E₁)] [TopologicalSpace (TotalSpace ℂ E₂)]
  [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁] [VectorBundle ℝ ℂ E₁]
  [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂] [VectorBundle ℝ ℂ E₂]
  [ContMDiffVectorBundle ∞ ℂ E₁ IB] [ContMDiffVectorBundle ∞ ℂ E₂ IB]

theorem hom_real_coordChange_smooth
    (e₁ e₁' : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E₁ → B))
    (e₂ e₂' : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E₂ → B))
    [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₁']
    [MemTrivializationAtlas e₂] [MemTrivializationAtlas e₂'] :
    ContMDiffOn IB 𝓘(ℝ, (ℂ →L[ℂ] ℂ) →L[ℝ] (ℂ →L[ℂ] ℂ)) ∞
      (fun b => (Pretrivialization.continuousLinearMapCoordChange
        (RingHom.id ℂ) e₁ e₁' e₂ e₂' b).restrictScalars ℝ)
      ((e₁.baseSet ∩ e₂.baseSet) ∩ (e₁'.baseSet ∩ e₂'.baseSet)) := by
  have h₁ := (complex_coordChange_one_smooth IB e₁' e₁).mono
    (show (e₁.baseSet ∩ e₂.baseSet) ∩ (e₁'.baseSet ∩ e₂'.baseSet) ⊆
      e₁'.baseSet ∩ e₁.baseSet from fun _ h => ⟨h.2.1, h.1.1⟩)
  have h₂ := (complex_coordChange_one_smooth IB e₂ e₂').mono
    (show (e₁.baseSet ∩ e₂.baseSet) ∩ (e₁'.baseSet ∩ e₂'.baseSet) ⊆
      e₂.baseSet ∩ e₂'.baseSet from fun _ h => ⟨h.1.2, h.2.2⟩)
  have hp := (complex_multiplier_smooth.comp_contMDiffOn h₂).clm_apply h₁
  have h := hom_multiplier_smooth.comp_contMDiffOn hp
  exact h.congr (fun b _ => hom_coordChange_eq_lsmul e₁ e₁' e₂ e₂' b)

/-- Real smooth geometry on the existing canonical complex Hom bundle. -/
theorem complexLineHom_real_smooth :
    letI := realVectorBundle (F := ℂ →L[ℂ] ℂ) (E := fun b => E₁ b →L[ℂ] E₂ b)
    ContMDiffVectorBundle ∞ (ℂ →L[ℂ] ℂ) (fun b => E₁ b →L[ℂ] E₂ b) IB := by
  letI := realVectorBundle (F := ℂ →L[ℂ] ℂ) (E := fun b => E₁ b →L[ℂ] E₂ b)
  constructor
  intro e e' he he'
  obtain ⟨e₁, e₂, h₁, h₂, heq⟩ := hom_atlas_decomposition e
  obtain ⟨e₁', e₂', h₁', h₂', heq'⟩ := hom_atlas_decomposition e'
  letI := h₁; letI := h₂; letI := h₁'; letI := h₂'
  subst e
  subst e'
  exact (hom_real_coordChange_smooth IB e₁ e₁' e₂ e₂').congr
    (fun b hb => hom_real_coordChange_eq e₁ e₁' e₂ e₂' b hb)

end KnotHolonomy.ContractRevision20261024.NativeComplexHomSmooth
