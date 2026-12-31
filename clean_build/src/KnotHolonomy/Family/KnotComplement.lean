import KnotHolonomy.Unknotting.KnotType
import KnotHolonomy.Unknotting.DiagramEquivalence.SphereAvoidance
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The actual open complement of a smooth sphere knot

`Complement K` is the subtype of the actual three-sphere consisting of points
outside the image of the existing smooth representative `K`. Compactness of
the source circle makes this image closed; hence its complement inherits the
smooth three-manifold structure of an open subset of the sphere.

An ambient homeomorphism carrying one actual embedded image onto another
restricts to a homeomorphism of these complements. Its genuine induced map
on based fundamental groups is a multiplicative equivalence. The basepoint
is transported by that restriction; no path-connectedness or independence
of arbitrary basepoints is assumed.

This open complement is not being identified with a compact knot exterior.
No tubular neighbourhood, peripheral torus, meridian/longitude, van Kampen
presentation, or identification with a particular knot family is asserted.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace KnotHolonomy.Family.KnotComplement

open KnotHolonomy.Unknotting.KnotType

/-- The image of an actual smooth circle representative is compact. -/
theorem image_isCompact (K : Representative) : IsCompact (range K) :=
  isCompact_range (map_continuous K)

/-- The image of an actual smooth circle representative is closed in `S³`. -/
theorem image_isClosed (K : Representative) : IsClosed (range K) :=
  (image_isCompact K).isClosed

/-- The genuine complement is an open subset of the actual three-sphere. -/
theorem complement_isOpen (K : Representative) : IsOpen (range K)ᶜ :=
  (image_isClosed K).isOpen_compl

/-- The open subset consisting of sphere points outside the embedded image. -/
def complementOpen (K : Representative) : TopologicalSpace.Opens S3 :=
  ⟨(range K)ᶜ, complement_isOpen K⟩

/-- The actual open knot complement, with its inherited subtype topology and atlas. -/
abbrev Complement (K : Representative) : Type := complementOpen K

/-- A complement point really is outside the representative's embedded image. -/
theorem point_not_mem_image {K : Representative} (p : Complement K) :
    (p : S3) ∉ range K := p.property

/-- The inherited smooth structure is the usual open-submanifold structure. -/
theorem complement_isManifold (K : Representative) :
    IsManifold (𝓡 3) ∞ (Complement K) := inferInstance

/-- The inclusion into the actual sphere is a genuine smooth embedding. -/
def inclusion (K : Representative) :
    TauCeti.SmoothEmbedding (𝓡 3) (𝓡 3) ∞ (Complement K) S3 :=
  TauCeti.SmoothEmbedding.ofOpens (complementOpen K)

@[simp] theorem inclusion_apply (K : Representative) (p : Complement K) :
    inclusion K p = (p : S3) := rfl

/-- Existing smooth sphere-avoidance supplies an actual point in every complement. -/
theorem complement_nonempty (K : Representative) : Nonempty (Complement K) := by
  obtain ⟨p, hp⟩ :=
    KnotHolonomy.Unknotting.DiagramEquivalence.representative_exists_omitted_point K
  exact ⟨⟨p, by rintro ⟨x, hx⟩; exact hp x hx⟩⟩

/-- A chosen actual complement point; no canonical basepoint is claimed. -/
def chosenPoint (K : Representative) : Complement K :=
  Classical.choice (complement_nonempty K)

/-- Image equality under a genuine ambient homeomorphism detects image membership. -/
theorem image_mem_iff {K L : Representative} (e : S3 ≃ₜ S3)
    (h : e '' range K = range L) (x : S3) :
    e x ∈ range L ↔ x ∈ range K := by
  rw [← h]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact e.injective hyx ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Restrict an actual ambient homeomorphism to the actual open complements. -/
def complementHomeomorph {K L : Representative} (e : S3 ≃ₜ S3)
    (h : e '' range K = range L) : Complement K ≃ₜ Complement L :=
  e.subtype (fun x => (not_congr (image_mem_iff e h x)).symm)

@[simp] theorem complementHomeomorph_apply_coe {K L : Representative}
    (e : S3 ≃ₜ S3) (h : e '' range K = range L) (p : Complement K) :
    (complementHomeomorph e h p : S3) = e (p : S3) := rfl

@[simp] theorem complementHomeomorph_symm_apply_coe {K L : Representative}
    (e : S3 ≃ₜ S3) (h : e '' range K = range L) (p : Complement L) :
    ((complementHomeomorph e h).symm p : S3) = e.symm (p : S3) := rfl

/-- Ambient smooth image equivalence also restricts to a genuine diffeomorphism. -/
def complementDiffeomorph {K L : Representative}
    (e : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) (h : e '' range K = range L) :
    Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L where
  toEquiv := (complementHomeomorph e.toHomeomorph h).toEquiv
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (complementOpen L) _).mp
    exact e.contMDiff.comp contMDiff_subtype_val
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (complementOpen K) _).mp
    exact e.symm.contMDiff.comp contMDiff_subtype_val

/-- The based fundamental group is Mathlib's group of actual based loop classes. -/
abbrev basedGroup (K : Representative) (p : Complement K) :=
  FundamentalGroup (Complement K) p

/-- A homeomorphism induces a genuine based fundamental-group equivalence. -/
def groupEquivOfHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (p : X) : FundamentalGroup X p ≃* FundamentalGroup Y (e p) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv).fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk p)

/-- Its forward map is exactly the standard induced map on fundamental groups. -/
theorem groupEquivOfHomeomorph_apply {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (p : X)
    (γ : FundamentalGroup X p) :
    groupEquivOfHomeomorph e p γ = FundamentalGroup.map ⟨e, e.continuous⟩ p γ := rfl

/-- Genuine ambient image transport induces a based complement-group equivalence. -/
def basedGroupEquiv {K L : Representative} (e : S3 ≃ₜ S3)
    (h : e '' range K = range L) (p : Complement K) :
    basedGroup K p ≃* basedGroup L (complementHomeomorph e h p) :=
  groupEquivOfHomeomorph (complementHomeomorph e h) p

/-- The complement equivalence sends a loop class by the actual restricted map. -/
theorem basedGroupEquiv_apply {K L : Representative} (e : S3 ≃ₜ S3)
    (h : e '' range K = range L) (p : Complement K) (γ : basedGroup K p) :
    basedGroupEquiv e h p γ =
      FundamentalGroup.map ⟨complementHomeomorph e h,
        (complementHomeomorph e h).continuous⟩ p γ := rfl

/-- Restrict the endpoint of an actual smooth ambient isotopy. -/
def isotopyHomeomorph {K L : Representative}
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3)
    (hΦ : Φ.final '' range K = range L) : Complement K ≃ₜ Complement L :=
  complementHomeomorph Φ.final.toHomeomorph hΦ

/-- Actual ambient isotopy induces equivalence at the transported actual basepoint. -/
def isotopyBasedGroupEquiv {K L : Representative}
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3)
    (hΦ : Φ.final '' range K = range L) (p : Complement K) :
    basedGroup K p ≃* basedGroup L (isotopyHomeomorph Φ hΦ p) :=
  basedGroupEquiv Φ.final.toHomeomorph hΦ p

/-- Image-based ambient equivalence supplies a chosen actual complement homeomorphism. -/
def ambientHomeomorph {K L : Representative} (h : AmbientEquiv K L) :
    Complement K ≃ₜ Complement L :=
  isotopyHomeomorph (Classical.choose h) (Classical.choose_spec h)

/-- Knot-type ambient equivalence preserves the actual group at the transported point. -/
def ambientBasedGroupEquiv {K L : Representative} (h : AmbientEquiv K L)
    (p : Complement K) : basedGroup K p ≃* basedGroup L (ambientHomeomorph h p) :=
  groupEquivOfHomeomorph (ambientHomeomorph h) p

/-- Equal actual knot types have isomorphic based complement groups at corresponding points. -/
theorem basedGroup_invariant {K L : Representative} (h : mk K = mk L)
    (p : Complement K) : ∃ q : Complement L, Nonempty (basedGroup K p ≃* basedGroup L q) :=
  ⟨ambientHomeomorph ((mk_eq_mk_iff K L).mp h) p,
    ⟨ambientBasedGroupEquiv ((mk_eq_mk_iff K L).mp h) p⟩⟩

end KnotHolonomy.Family.KnotComplement


