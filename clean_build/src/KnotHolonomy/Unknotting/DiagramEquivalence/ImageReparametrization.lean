import KnotHolonomy.Unknotting.KnotType
import Mathlib.Geometry.Manifold.Immersion

/-!
# Actual source reparametrization of equal embedded knot images

Equal images of genuine smooth circle embeddings determine a source bijection.
Its continuity follows from the target embedding's induced topology. Smoothness
in both directions follows from the actual immersion chart normal form, through
Mathlib's `ContMDiff.iff_comp_isImmersion`. No source smoothness or image-to-source
reparametrization conclusion is assumed.
-/

noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence.ImageReparametrization

open KnotType

/-- The unique source point of `K` mapping to the given point of `L`.
Existence uses equality of the actual image sets. -/
def sourceMap (K L : Representative) (h : Set.range K = Set.range L) : Circle → Circle :=
  fun z => Classical.choose (show ∃ x, K x = L z from by
    change L z ∈ Set.range K
    rw [h]
    exact Set.mem_range_self z)

/-- The chosen source point has exactly the required embedded value. -/
theorem sourceMap_apply (K L : Representative) (h : Set.range K = Set.range L) (z : Circle) :
    K (sourceMap K L h z) = L z :=
  Classical.choose_spec (show ∃ x, K x = L z from by
    change L z ∈ Set.range K
    rw [h]
    exact Set.mem_range_self z)

/-- Composing the actual source inverse with the embedding recovers `L`. -/
theorem comp_sourceMap (K L : Representative) (h : Set.range K = Set.range L) :
    (K : Circle → S3) ∘ sourceMap K L h = L :=
  funext (sourceMap_apply K L h)

/-- Injectivity of the embeddings makes the reversed source map a left inverse. -/
theorem sourceMap_left_inv (K L : Representative) (h : Set.range K = Set.range L) :
    Function.LeftInverse (sourceMap L K h.symm) (sourceMap K L h) := by
  intro z
  apply L.isEmbedding.injective
  rw [sourceMap_apply, sourceMap_apply]

/-- The same image equality determines an actual equivalence of source circles. -/
def sourceEquivOfRangeEq (K L : Representative) (h : Set.range K = Set.range L) :
    Circle ≃ Circle where
  toFun := sourceMap K L h
  invFun := sourceMap L K h.symm
  left_inv := sourceMap_left_inv K L h
  right_inv := sourceMap_left_inv L K h.symm

/-- The inducing topology of the embedded source makes its actual inverse continuous. -/
theorem continuous_sourceMap (K L : Representative) (h : Set.range K = Set.range L) :
    Continuous (sourceMap K L h) := by
  apply K.isEmbedding.isInducing.continuous_iff.mpr
  rw [comp_sourceMap]
  exact L.contMDiff.continuous

/-- The actual source inverse is smooth. The immersion theorem cancels the
local inclusion in chart normal form; the composite is exactly the smooth `L`. -/
theorem contMDiff_sourceMap (K L : Representative) (h : Set.range K = Set.range L) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (sourceMap K L h) := by
  apply (ContMDiff.iff_comp_isImmersion K.isImmersion).mpr
  refine ⟨continuous_sourceMap K L h, ?_⟩
  rw [comp_sourceMap]
  exact L.contMDiff

/-- Equal actual embedded images give an actual smooth source diffeomorphism.
Orientation is unrestricted, as required for unoriented knot representatives. -/
def sourceDiffeomorphOfRangeEq (K L : Representative) (h : Set.range K = Set.range L) :
    Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toEquiv := sourceEquivOfRangeEq K L h
  contMDiff_toFun := contMDiff_sourceMap K L h
  contMDiff_invFun := contMDiff_sourceMap L K h.symm

/-- Pointwise equality for the constructed smooth source reparametrization. -/
@[simp] theorem sourceDiffeomorphOfRangeEq_apply
    (K L : Representative) (h : Set.range K = Set.range L) (z : Circle) :
    K (sourceDiffeomorphOfRangeEq K L h z) = L z :=
  sourceMap_apply K L h z

/-- Reparametrizing the bundled source gives the other representative exactly. -/
@[simp] theorem compDiffeomorph_sourceDiffeomorphOfRangeEq
    (K L : Representative) (h : Set.range K = Set.range L) :
    K.compDiffeomorph (sourceDiffeomorphOfRangeEq K L h) = L := by
  apply TauCeti.SmoothEmbedding.ext
  exact sourceDiffeomorphOfRangeEq_apply K L h
/-- The inverse source diffeomorphism gives the reverse pointwise equality. -/
@[simp] theorem sourceDiffeomorphOfRangeEq_symm_apply
    (K L : Representative) (h : Set.range K = Set.range L) (z : Circle) :
    L ((sourceDiffeomorphOfRangeEq K L h).symm z) = K z :=
  sourceMap_apply L K h.symm z

/-- Equality of embedded image sets has a genuine smooth source witness. -/
theorem exists_sourceDiffeomorph_of_range_eq
    (K L : Representative) (h : Set.range K = Set.range L) :
    ∃ ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle, ∀ z, K (ρ z) = L z :=
  ⟨sourceDiffeomorphOfRangeEq K L h, sourceDiffeomorphOfRangeEq_apply K L h⟩

/-- An ambient equivalence of images admits a pointwise source reparametrization. -/
theorem exists_pointwise_of_ambientEquiv
    {K L : Representative} (h : AmbientEquiv K L) :
    ∃ (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle),
      ∀ z, Φ.final (K z) = L (ρ z) := by
  obtain ⟨Φ, hΦ⟩ := h
  let M : Representative := KnotType.move Φ K
  have hm : Set.range M = Set.range L := by
    change Set.range (K.transDiffeomorph Φ.final) = Set.range L
    rw [TauCeti.SmoothEmbedding.range_transDiffeomorph]
    exact hΦ
  refine ⟨Φ, (sourceDiffeomorphOfRangeEq M L hm).symm, ?_⟩
  intro z
  exact (sourceDiffeomorphOfRangeEq_symm_apply M L hm z).symm

end KnotHolonomy.Unknotting.DiagramEquivalence.ImageReparametrization


