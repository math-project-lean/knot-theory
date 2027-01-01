import KnotHolonomy.ContractRevision20261114.SmallBaseTargetCompactSupportHomeomorphismFLinear074

/-!
SOURCE-FIRST / UNBUILT. Four finite laws for the SAME actual066 Hc homeo
maps and their qualified FLinearEquiv wrapper. Actual066 is COVARIANT:
e:X~=Y gives HcX->HcY via cohomology pullback along inverse support-pair e.

For identity/composition, actual compact images are equal by the existing
Compacts.map_id/map_comp. We use that equality as an ACTUAL homOfLE in the
original compact poset, with its identity-ambient supportPairMap; we do
not silently identify two dependent support-group carriers. The inverse
pair maps compose in the correct reversed order. PUBLIC contravariant
cohomology composition, original066 kappa readback, colimit.w and
colimit.hom_ext prove both Hc equations. No global j! cancellation.

Only then are those equations evaluated on the already-qualified SAME
FLinearEquiv toFun. Its hom/inverse construction is unchanged. No new
functor framework, group action, F-module, global instance, carrier or
Qobject is introduced. Both spaces/all intermediate spaces are Type0;
target T.u/Runit.u and F.v remain independent, all degrees and empty
spaces/compacts are included, no T2/LC/orientation/isometry/nonempty
condition is imposed. Original SOURCE+1/SAME/allquantifiers unchanged.
Positive native deck versus contravariant pullback, eta versus eta^-1,
genuine finiteGamma sector, variableLS/PD/fullA8 remain separate OPEN.
Lean/import/guard/probe/PC/network/download/transfer/spawn0.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261114.SmallBaseTargetCompactSupportHomeomorphismLaws074

open Set CategoryTheory CategoryTheory.Limits TopologicalSpace
open KnotHolonomy.Geometry.SurfaceHomology
open CompactSupportCohomology064 SmallBaseTargetCompactSupportCohomology074
open SmallBaseTargetCompactSupportHomeomorphism074
open SmallBaseTargetCompactSupportFModule074
open SmallBaseTargetCompactSupportHomeomorphismFLinear074

universe u v

/-- Identity law on the EXACT066 Hc morphism, not a chosen representative. -/
theorem targetCompactSupportHomeomorphIso_refl (X : Type) [TopologicalSpace X]
    (T : ModuleCat.{u} ℚ) (n : ℕ) :
    (targetCompactSupportHomeomorphIso (Homeomorph.refl X) T n).hom =
      𝟙 (targetCompactSupportCohomology X T n) := by
  apply colimit.hom_ext
  intro K
  let L := (compactPushFunctor (Homeomorph.refl X)).obj K
  let D := targetSupportCohomologyDiagram (X := X) T n
  have hLK : L ≤ K := by
    change Compacts.map id continuous_id K ≤ K
    exact le_of_eq (Compacts.map_id K)
  have himage (x : X) :
      x ∈ (K : Set X)ᶜ ↔ x ∈ (Homeomorph.refl X) ⁻¹' ((L : Set X)ᶜ) := by
    change x ∉ (K : Set X) ↔ x ∉ id '' (K : Set X)
    constructor
    · intro hx ⟨x', hx', heq⟩
      exact hx (heq ▸ hx')
    · intro hx hxK
      exact hx ⟨x, hxK, rfl⟩
  let p : supportPair K ≅ supportPair L :=
    TopPair.ofSubsetIso (X := TopCat.of X) (Y := TopCat.of X) (Homeomorph.refl X) himage
  have hp : supportPairMap hLK ≫ p.inv = 𝟙 (supportPair K) := by
    apply TopPair.hom_ext_of_fst
    rfl
  have hstage : (targetSupportCohomologyHomeomorphNatIso (Homeomorph.refl X) T n).hom.app K ≫
      D.map (homOfLE hLK) = 𝟙 (D.obj K) := by
    change TopPair.singularCohomologyMap
        (R := rationalCoefficient.{u}) (k := ℚ) (M := T) p.inv n ≫
      TopPair.singularCohomologyMap
        (R := rationalCoefficient.{u}) (k := ℚ) (M := T) (supportPairMap hLK) n = 𝟙 _
    rw [← TopPair.singularCohomologyMap_comp, hp, TopPair.singularCohomologyMap_id]
  have hw : D.map (homOfLE hLK) ≫ targetSupportClassToColimit T n K =
      targetSupportClassToColimit T n L := colimit.w D (homOfLE hLK)
  calc
    _ = (targetSupportCohomologyHomeomorphNatIso (Homeomorph.refl X) T n).hom.app K ≫
        targetSupportClassToColimit T n L :=
      targetCompactSupportHomeomorphIso_ι_hom (Homeomorph.refl X) T n K
    _ = (targetSupportCohomologyHomeomorphNatIso (Homeomorph.refl X) T n).hom.app K ≫
        (D.map (homOfLE hLK) ≫ targetSupportClassToColimit T n K) := by rw [hw]
    _ = ((targetSupportCohomologyHomeomorphNatIso (Homeomorph.refl X) T n).hom.app K ≫
        D.map (homOfLE hLK)) ≫ targetSupportClassToColimit T n K := (Category.assoc _ _ _).symm
    _ = targetSupportClassToColimit T n K := by rw [hstage, Category.id_comp]
    _ = _ := (Category.comp_id _).symm

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Covariance in the actual homeomorphism: first e, then f. Equality of
compact images is used only through the original diagram's actual leg. -/
theorem targetCompactSupportHomeomorphIso_trans (e : X ≃ₜ Y) (f : Y ≃ₜ Z)
    (T : ModuleCat.{u} ℚ) (n : ℕ) :
    (targetCompactSupportHomeomorphIso (e.trans f) T n).hom =
      (targetCompactSupportHomeomorphIso e T n).hom ≫
        (targetCompactSupportHomeomorphIso f T n).hom := by
  apply colimit.hom_ext
  intro K
  let L := (compactPushFunctor (e.trans f)).obj K
  let M := (compactPushFunctor f).obj ((compactPushFunctor e).obj K)
  let D := targetSupportCohomologyDiagram (X := Z) T n
  have hLM : L ≤ M := by
    change Compacts.map (f ∘ e) (f.continuous.comp e.continuous) K ≤
      Compacts.map f f.continuous (Compacts.map e e.continuous K)
    exact le_of_eq (Compacts.map_comp f e f.continuous e.continuous K)
  let p {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
      (g : A ≃ₜ B) (J : Compacts A) :
      supportPair J ≅ supportPair ((compactPushFunctor g).obj J) := by
    have himage (x : A) :
        x ∈ (J : Set A)ᶜ ↔ x ∈ g ⁻¹' (((compactPushFunctor g).obj J : Set B)ᶜ) := by
      change x ∉ (J : Set A) ↔ g x ∉ g '' (J : Set A)
      constructor
      · intro hx ⟨x', hx', heq⟩
        exact hx ((g.injective heq) ▸ hx')
      · intro hx hxJ
        exact hx ⟨x, hxJ, rfl⟩
    exact TopPair.ofSubsetIso (X := TopCat.of A) (Y := TopCat.of B) g himage
  have hp : supportPairMap hLM ≫ (p (e.trans f) K).inv =
      (p f ((compactPushFunctor e).obj K)).inv ≫ (p e K).inv := by
    apply TopPair.hom_ext_of_fst
    rfl
  have hstage : (targetSupportCohomologyHomeomorphNatIso (e.trans f) T n).hom.app K ≫
      D.map (homOfLE hLM) =
        (targetSupportCohomologyHomeomorphNatIso e T n).hom.app K ≫
          (targetSupportCohomologyHomeomorphNatIso f T n).hom.app ((compactPushFunctor e).obj K) := by
    change TopPair.singularCohomologyMap
        (R := rationalCoefficient.{u}) (k := ℚ) (M := T) (p (e.trans f) K).inv n ≫
      TopPair.singularCohomologyMap
        (R := rationalCoefficient.{u}) (k := ℚ) (M := T) (supportPairMap hLM) n =
      TopPair.singularCohomologyMap
        (R := rationalCoefficient.{u}) (k := ℚ) (M := T) (p e K).inv n ≫
      TopPair.singularCohomologyMap
        (R := rationalCoefficient.{u}) (k := ℚ) (M := T)
        (p f ((compactPushFunctor e).obj K)).inv n
    rw [← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp]
    exact congrArg
      (fun g : supportPair M ⟶ supportPair K =>
        TopPair.singularCohomologyMap (R := rationalCoefficient.{u}) (k := ℚ) (M := T) g n) hp
  have hw : D.map (homOfLE hLM) ≫ targetSupportClassToColimit T n M =
      targetSupportClassToColimit T n L := colimit.w D (homOfLE hLM)
  calc
    _ = (targetSupportCohomologyHomeomorphNatIso (e.trans f) T n).hom.app K ≫
        targetSupportClassToColimit T n L :=
      targetCompactSupportHomeomorphIso_ι_hom (e.trans f) T n K
    _ = (targetSupportCohomologyHomeomorphNatIso (e.trans f) T n).hom.app K ≫
        (D.map (homOfLE hLM) ≫ targetSupportClassToColimit T n M) := by rw [hw]
    _ = ((targetSupportCohomologyHomeomorphNatIso (e.trans f) T n).hom.app K ≫
        D.map (homOfLE hLM)) ≫ targetSupportClassToColimit T n M := (Category.assoc _ _ _).symm
    _ = ((targetSupportCohomologyHomeomorphNatIso e T n).hom.app K ≫
        (targetSupportCohomologyHomeomorphNatIso f T n).hom.app ((compactPushFunctor e).obj K)) ≫
          targetSupportClassToColimit T n M := by rw [hstage]
    _ = (targetSupportCohomologyHomeomorphNatIso e T n).hom.app K ≫
        ((targetSupportCohomologyHomeomorphNatIso f T n).hom.app ((compactPushFunctor e).obj K) ≫
          targetSupportClassToColimit T n M) := Category.assoc _ _ _
    _ = (targetSupportCohomologyHomeomorphNatIso e T n).hom.app K ≫
        (targetSupportClassToColimit T n ((compactPushFunctor e).obj K) ≫
          (targetCompactSupportHomeomorphIso f T n).hom) := by
      rw [targetCompactSupportHomeomorphIso_ι_hom]
    _ = ((targetSupportCohomologyHomeomorphNatIso e T n).hom.app K ≫
        targetSupportClassToColimit T n ((compactPushFunctor e).obj K)) ≫
          (targetCompactSupportHomeomorphIso f T n).hom := (Category.assoc _ _ _).symm
    _ = (targetSupportClassToColimit T n K ≫ (targetCompactSupportHomeomorphIso e T n).hom) ≫
        (targetCompactSupportHomeomorphIso f T n).hom := by
      rw [targetCompactSupportHomeomorphIso_ι_hom]
    _ = _ := Category.assoc _ _ _

variable {F : Type v} [Semiring F]

/-- Identity readback on the already-produced SAME FLinearEquiv. -/
theorem targetCompactSupportHomeomorphFLinearEquiv_refl (X : Type) [TopologicalSpace X]
    (T : ModuleCat.{u} ℚ) [Module F T] [SMulCommClass ℚ F T] (n : ℕ) :
    letI := targetCompactSupportFModule (F := F) X T n
    targetCompactSupportHomeomorphFLinearEquiv (F := F) (Homeomorph.refl X) T n =
      LinearEquiv.refl F (targetCompactSupportCohomology X T n) := by
  letI := targetCompactSupportFModule (F := F) X T n
  apply LinearEquiv.ext
  intro z
  change (targetCompactSupportHomeomorphIso (Homeomorph.refl X) T n).hom.hom z = z
  exact congrArg
    (fun g : targetCompactSupportCohomology X T n ⟶ targetCompactSupportCohomology X T n => g.hom z)
    (targetCompactSupportHomeomorphIso_refl X T n)

/-- Composition readback on EXACT qualified FLinearEquiv toFun. No
positive-deck group/action or eta-character convention is asserted here. -/
theorem targetCompactSupportHomeomorphFLinearEquiv_trans (e : X ≃ₜ Y) (f : Y ≃ₜ Z)
    (T : ModuleCat.{u} ℚ) [Module F T] [SMulCommClass ℚ F T] (n : ℕ) :
    letI := targetCompactSupportFModule (F := F) X T n
    letI := targetCompactSupportFModule (F := F) Y T n
    letI := targetCompactSupportFModule (F := F) Z T n
    targetCompactSupportHomeomorphFLinearEquiv (F := F) (e.trans f) T n =
      (targetCompactSupportHomeomorphFLinearEquiv (F := F) e T n).trans
        (targetCompactSupportHomeomorphFLinearEquiv (F := F) f T n) := by
  letI := targetCompactSupportFModule (F := F) X T n
  letI := targetCompactSupportFModule (F := F) Y T n
  letI := targetCompactSupportFModule (F := F) Z T n
  apply LinearEquiv.ext
  intro z
  change (targetCompactSupportHomeomorphIso (e.trans f) T n).hom.hom z =
    (targetCompactSupportHomeomorphIso f T n).hom.hom
      ((targetCompactSupportHomeomorphIso e T n).hom.hom z)
  exact congrArg
    (fun g : targetCompactSupportCohomology X T n ⟶ targetCompactSupportCohomology Z T n => g.hom z)
    (targetCompactSupportHomeomorphIso_trans e f T n)

end KnotHolonomy.ContractRevision20261114.SmallBaseTargetCompactSupportHomeomorphismLaws074
