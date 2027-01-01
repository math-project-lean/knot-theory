import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11CompactHomeomorph
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11ForgetSupport

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Function CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
open PD07Reentry1056 DG01

/-- Removes only the bookkeeping cast in the original restriction.
Its morphism is the actual inclusion of quotient pairs. -/
def intrinsicSupportPair (Y : TopCat.{0}) (O : Set Y)
    (K : CompactSupportIndex (TopCat.of O)) :
    TopPair.ofSubset (X := TopCat.of O) K.valᶜ ⟶
      TopPair.ofSubset (X := Y) (imageCompactSupport Y O K).valᶜ :=
  TopPair.ofSubsetMap (openInclusion Y O) (fun p hp him => by
    obtain ⟨z,hz,he⟩ := him
    exact hp ((Subtype.ext he : z = p) ▸ hz))

theorem supportCohomology_cast_map {X Y : TopCat.{0}} {S T : Set X} {B : Set Y}
    (h : S = T) (q : ℕ)
    (f : TopPair.ofSubset (X := X) Sᶜ ⟶ TopPair.ofSubset (X := Y) B)
    (g : TopPair.ofSubset (X := X) Tᶜ ⟶ TopPair.ofSubset (X := Y) B)
    (hf : TopPair.Hom.fst f = TopPair.Hom.fst g) :
    TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff) f q ≫
        eqToHom (congrArg (fun s => supportCohomology X coeff s q) h) =
      TopPair.singularCohomologyMap g q := by
  subst T
  simp only [eqToHom_refl,Category.comp_id]
  congr 1
  exact TopPair.hom_ext_of_fst f hf

theorem intrinsicRestriction_pair (Y : TopCat.{0}) (O : Set Y)
    (K : CompactSupportIndex (TopCat.of O)) (q : ℕ) :
    intrinsicRestriction Y O K q =
      TopPair.singularCohomologyMap (intrinsicSupportPair Y O K) q := by
  exact supportCohomology_cast_map (imageCompactSupport_preimage Y O K) q
    (TopPair.excisionMap O (imageCompactSupport Y O K).valᶜ)
    (intrinsicSupportPair Y O K) rfl

variable {X Y : TopCat.{0}} {O : Set X} {V : Set Y}
variable (f : X ⟶ Y) (hf : Injective f) (e : O ≃ₜ V)
variable (he : ∀ p : O, f p.val = (e p).val)

def embeddedSupportPair (K : CompactSupportIndex (TopCat.of O)) :
    TopPair.ofSubset (X := X) (imageCompactSupport X O K).valᶜ ⟶
      TopPair.ofSubset (X := Y) (imageCompactSupport Y V (homeoSupportIndex (X := TopCat.of O) (Y := TopCat.of V) e K)).valᶜ :=
  TopPair.ofSubsetMap f (fun p hp him => by
    obtain ⟨v,⟨z,hz,hze⟩,hvp⟩ := him
    have hzp : z.val = p := hf (by rw [he,hze]; exact hvp)
    exact hp ⟨z,hz,hzp⟩)

theorem embeddedSupportPair_square (K : CompactSupportIndex (TopCat.of O)) :
    intrinsicSupportPair X O K ≫ embeddedSupportPair f hf e he K =
      (homeoSupportPairIso (X := TopCat.of O) (Y := TopCat.of V) e K).hom ≫
        intrinsicSupportPair Y V (homeoSupportIndex (X := TopCat.of O) (Y := TopCat.of V) e K) := by
  apply TopPair.hom_ext_of_fst
  ext p
  exact he p

theorem embeddedRestriction_square (q : ℕ) (K : CompactSupportIndex (TopCat.of O)) :
    TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff)
        (embeddedSupportPair f hf e he K) q ≫ intrinsicRestriction X O K q =
      intrinsicRestriction Y V (homeoSupportIndex (X := TopCat.of O) (Y := TopCat.of V) e K) q ≫
        (homeoSupportStageIso (X := TopCat.of O) (Y := TopCat.of V) e q K).inv := by
  rw [intrinsicRestriction_pair,intrinsicRestriction_pair]
  change TopPair.singularCohomologyMap (embeddedSupportPair f hf e he K) q ≫
      TopPair.singularCohomologyMap (intrinsicSupportPair X O K) q =
    TopPair.singularCohomologyMap (intrinsicSupportPair Y V (homeoSupportIndex (X := TopCat.of O) (Y := TopCat.of V) e K)) q ≫
      TopPair.singularCohomologyMap (homeoSupportPairIso (X := TopCat.of O) (Y := TopCat.of V) e K).hom q
  rw [←TopPair.singularCohomologyMap_comp,←TopPair.singularCohomologyMap_comp,
    embeddedSupportPair_square f hf e he K]

theorem embeddedExtension_square [T2Space X] [T2Space Y]
    (hO : IsOpen O) (hV : IsOpen V) (q : ℕ) (K : CompactSupportIndex (TopCat.of O)) :
    (homeoSupportStageIso (X := TopCat.of O) (Y := TopCat.of V) e q K).hom ≫
        intrinsicCompactExtension Y V hV (homeoSupportIndex (X := TopCat.of O) (Y := TopCat.of V) e K) q ≫
        TopPair.singularCohomologyMap (embeddedSupportPair f hf e he K) q =
      intrinsicCompactExtension X O hO K q := by
  letI := intrinsicRestriction_isIso X O hO K q
  apply (cancel_mono (intrinsicRestriction X O K q)).mp
  rw [Category.assoc,Category.assoc,embeddedRestriction_square]
  rw [←Category.assoc (intrinsicCompactExtension Y V hV (homeoSupportIndex (X := TopCat.of O) (Y := TopCat.of V) e K) q),
    intrinsic_extension_restrict,Category.id_comp,
    (homeoSupportStageIso (X := TopCat.of O) (Y := TopCat.of V) e q K).hom_inv_id,intrinsic_extension_restrict]

#print axioms intrinsicRestriction_pair
#print axioms embeddedExtension_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
