import TauCeti.KnotTheory.SmoothLink.Isotopy

/-!
# Unparametrized, unoriented smooth knot types in the three-sphere

The representatives and ambient motions are the existing Tau Ceti geometric
objects. A representative is a smooth embedding of the standard circle into
`S³`, and equivalence means that the time-one map of a smooth ambient isotopy
carries one image onto the other. Equality of images forgets the entire source
parametrization, including its orientation. Requiring a diffeotopy starting at
the identity retains the usual ambient-isotopy convention; this is not a
quotient by arbitrary ambient diffeomorphisms.

The distinguished unknot is Tau Ceti's explicit great circle in the first
coordinate plane of `ℝ⁴`. No crossing-change relation or unknotting theorem is
assumed in this file.
-/

noncomputable section

open Set
open scoped Manifold ContDiff EuclideanSpace

namespace KnotHolonomy.Unknotting.KnotType

/-- The standard smooth three-sphere, realized as the unit sphere in `ℝ⁴`. -/
abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A parametrized smooth circle embedded in the actual three-sphere. -/
abbrev Representative := TauCeti.SmoothCircleEmbedding (𝓡 3) S3

/-- Smooth ambient equivalence of images. The ambient motion begins at the
identity, and the circle parametrization and orientation are discarded. -/
def AmbientEquiv (K L : Representative) : Prop :=
  ∃ Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3,
    Φ.final '' Set.range K = Set.range L

namespace AmbientEquiv

/-- The constant ambient motion witnesses reflexivity. -/
@[refl] theorem refl (K : Representative) : AmbientEquiv K K := by
  refine ⟨TauCeti.Diffeotopy.refl (𝓡 3) ∞ S3, ?_⟩
  simp only [TauCeti.Diffeotopy.final_refl, Diffeomorph.coe_refl, Set.image_id]

/-- Inverting the ambient motion witnesses symmetry. -/
@[symm] theorem symm {K L : Representative} (h : AmbientEquiv K L) :
    AmbientEquiv L K := by
  obtain ⟨Φ, hΦ⟩ := h
  refine ⟨Φ.symm, ?_⟩
  rw [TauCeti.Diffeotopy.final_symm, ← hΦ]
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, hzx⟩
    have hzx' : z = x := (Φ.final.symm_apply_apply z).symm.trans hzx
    exact hzx' ▸ hz
  · intro hx
    exact ⟨Φ.final x, ⟨x, hx, rfl⟩, Φ.final.symm_apply_apply x⟩

/-- Pointwise composition of ambient motions witnesses transitivity. -/
@[trans] theorem trans {K L M : Representative}
    (hKL : AmbientEquiv K L) (hLM : AmbientEquiv L M) :
    AmbientEquiv K M := by
  obtain ⟨Φ, hΦ⟩ := hKL
  obtain ⟨Ψ, hΨ⟩ := hLM
  refine ⟨Φ.trans Ψ, ?_⟩
  rw [TauCeti.Diffeotopy.final_trans, Diffeomorph.coe_trans,
    Set.image_comp, hΦ, hΨ]

/-- The image-based ambient relation is an equivalence relation. -/
theorem equivalence : Equivalence AmbientEquiv :=
  ⟨refl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Equal embedded images are equivalent using the constant ambient motion. -/
theorem of_ranges {K L : Representative} (h : Set.range K = Set.range L) :
    AmbientEquiv K L := by
  refine ⟨TauCeti.Diffeotopy.refl (𝓡 3) ∞ S3, ?_⟩
  simpa only [TauCeti.Diffeotopy.final_refl, Diffeomorph.coe_refl, Set.image_id] using h

/-- Pointwise transport is sufficient for the weaker image-based relation. -/
theorem of_diffeotopy {K L : Representative}
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3)
    (hΦ : ∀ x, Φ.final (K x) = L x) : AmbientEquiv K L := by
  refine ⟨Φ, ?_⟩
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, (hΦ x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨K x, ⟨x, rfl⟩, hΦ x⟩

/-- Tau Ceti's pointwise ambient isotopy of singleton links descends to the
unparametrized, unoriented relation. -/
theorem of_singleton_isotopic {K L : Representative}
    (h : TauCeti.SmoothLinkEmbedding.SmoothAmbientIsotopic
      (TauCeti.SmoothLinkEmbedding.singleton K)
      (TauCeti.SmoothLinkEmbedding.singleton L)) : AmbientEquiv K L := by
  obtain ⟨Φ, hΦ⟩ := TauCeti.SmoothLinkEmbedding.smoothAmbientIsotopic_def.mp h
  apply of_diffeotopy Φ
  intro x
  simpa only [TauCeti.SmoothLinkEmbedding.singleton_apply] using hΦ 0 x

end AmbientEquiv

/-- Smooth ambient equivalence of images as a setoid on Tau Ceti representatives. -/
def representativeSetoid : Setoid Representative where
  r := AmbientEquiv
  iseqv := AmbientEquiv.equivalence

/-- An unparametrized, unoriented smooth knot type in `S³`, up to ambient isotopy. -/
def Knot := Quotient representativeSetoid

/-- Pass from a smooth geometric representative to its knot type. -/
def mk (K : Representative) : Knot := Quotient.mk representativeSetoid K

/-- The actual standard great-circle representative of the unknot. -/
abbrev unknotRepresentative : Representative := TauCeti.unknot

/-- The knot type of the standard great circle in `S³`. -/
def unknot : Knot := mk unknotRepresentative

instance : Inhabited Knot := ⟨unknot⟩

/-- Equality of knot types is exactly ambient equivalence of the embedded images. -/
theorem mk_eq_mk_iff (K L : Representative) : mk K = mk L ↔ AmbientEquiv K L :=
  Quotient.eq

/-- Every knot type has a smooth geometric representative. -/
theorem mk_surjective : Function.Surjective mk := by
  intro k
  exact Quotient.exists_rep k

/-- Parametrizations with the same image determine the same knot type. -/
theorem equal_ranges {K L : Representative} (h : Set.range K = Set.range L) :
    mk K = mk L :=
  (mk_eq_mk_iff K L).2 (AmbientEquiv.of_ranges h)

/-- Every smooth source reparametrization preserves the knot type, including
orientation-reversing reparametrizations. -/
@[simp] theorem mk_compDiffeomorph (K : Representative)
    (e : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) : mk (K.compDiffeomorph e) = mk K :=
  equal_ranges (TauCeti.SmoothEmbedding.range_compDiffeomorph K e)

/-- Reversing the source orientation preserves the unoriented knot type. -/
@[simp] theorem mk_reverse (K : Representative) : mk K.reverse = mk K :=
  equal_ranges (TauCeti.SmoothCircleEmbedding.range_reverse K)

/-- Rotating the circle parameter preserves the knot type. -/
@[simp] theorem mk_rotate (K : Representative) (a : Circle) : mk (K.rotate a) = mk K :=
  equal_ranges (TauCeti.SmoothCircleEmbedding.range_rotate K a)

/-- Move a representative by the endpoint of an actual ambient isotopy. -/
def move (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (K : Representative) : Representative :=
  K.transDiffeomorph Φ.final

/-- Endpoint ambient transport does not change the knot type. -/
@[simp] theorem mk_move (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (K : Representative) :
    mk (move Φ K) = mk K := by
  apply (mk_eq_mk_iff _ _).2
  apply AmbientEquiv.symm
  exact ⟨Φ, (TauCeti.SmoothEmbedding.range_transDiffeomorph K Φ.final).symm⟩

/-- Tau Ceti's stronger pointwise singleton isotopy implies equality of our
unparametrized, unoriented knot types. -/
theorem mk_eq_of_singleton_isotopic {K L : Representative}
    (h : TauCeti.SmoothLinkEmbedding.SmoothAmbientIsotopic
      (TauCeti.SmoothLinkEmbedding.singleton K)
      (TauCeti.SmoothLinkEmbedding.singleton L)) : mk K = mk L :=
  (mk_eq_mk_iff K L).2 (AmbientEquiv.of_singleton_isotopic h)

end KnotHolonomy.Unknotting.KnotType




