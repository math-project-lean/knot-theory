import KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceBoundary

/-! # The constructed half-space-domain inclusion is a genuine smooth embedding -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
variable {n : ℕ} [NeZero n] {S : Set (EN n)}
local instance : Coe (EuclideanHalfSpace n) (EN n) := ⟨fun x => x.val⟩

/-- The atlas and ambient chart give the actual inclusion its local half-space normal form. -/
theorem subtypeVal_isImmersionOfComplement (C : S → AmbientHalfspaceChart S)
    (hC : ∀ x : S, (x : EN n) ∈ (C x).ambient.source) :
    letI := chartedSpace C hC
    IsImmersionOfComplement Unit (𝓡∂ n) 𝓘(ℝ, EN n) ∞ (Subtype.val : S → EN n) := by
  let := chartedSpace C hC
  let := isManifold C hC
  intro x
  have hdom : (C x).chart x ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ S :=
    IsManifold.subset_maximalAtlas ⟨x, rfl⟩
  have hcod : (C x).ambient ∈ IsManifold.maximalAtlas 𝓘(ℝ, EN n) ∞ (EN n) :=
    ((C x).ambient.mem_maximalAtlas_of_contMDiffOn
      (C x).smooth.contMDiffOn (C x).smooth_symm.contMDiffOn)
  apply IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
    (ContinuousLinearEquiv.prodUnique ℝ (EN n) Unit) ((C x).chart x) (C x).ambient
    (hC x) (hC x) hdom hcod
  intro u hu
  have hu' : (𝓡∂ n).symm u ∈ ((C x).chart x).target ∧ u ∈ range (𝓡∂ n) := by
    rwa [OpenPartialHomeomorph.extend_target] at hu
  have hcoord : ((𝓡∂ n).symm u : EN n) = u := (𝓡∂ n).right_inv hu'.2
  have ht : ((𝓡∂ n).symm u : EN n) ∈ (C x).ambient.target := hu'.1
  rw [hcoord] at ht
  have hval : (((C x).chart x).symm ((𝓡∂ n).symm u) : EN n) =
      (C x).ambient.symm ((𝓡∂ n).symm u) :=
    halfspaceChart_symm_val x (C x).ambient (C x).cut hu'.1
  change (C x).ambient ((((C x).chart x).symm ((𝓡∂ n).symm u) : EN n)) = u
  rw [hval, hcoord, (C x).ambient.right_inv ht]

/-- The literal subtype inclusion is a smooth embedding for the constructed atlas. -/
theorem subtypeVal_isSmoothEmbedding (C : S → AmbientHalfspaceChart S)
    (hC : ∀ x : S, (x : EN n) ∈ (C x).ambient.source) :
    letI := chartedSpace C hC
    IsSmoothEmbedding (𝓡∂ n) 𝓘(ℝ, EN n) ∞ (Subtype.val : S → EN n) := by
  let := chartedSpace C hC
  exact ⟨(subtypeVal_isImmersionOfComplement C hC).isImmersion, Topology.IsEmbedding.subtypeVal⟩

theorem subtypeVal_contMDiff (C : S → AmbientHalfspaceChart S)
    (hC : ∀ x : S, (x : EN n) ∈ (C x).ambient.source) :
    letI := chartedSpace C hC
    ContMDiff (𝓡∂ n) 𝓘(ℝ, EN n) ∞ (Subtype.val : S → EN n) := by
  let := chartedSpace C hC
  exact (subtypeVal_isSmoothEmbedding C hC).contMDiff

end KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
