import KnotHolonomy.ContractRevision20261114.SmallBaseTargetCompactSupportCohomology074
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.NatIso
import Mathlib.Topology.Sets.Compacts

/-!
SOURCE-FIRST SMALL-BASE TYPED DRAFT / UNBUILT. Exactly five literal heads.
Both spaces X,Y and all their actual support pairs have universe0. The
coefficient category has arbitrary carrier universeu: original chain
Runit is rationalCoefficient.{u}=ULiftQ, scalar ring Q is in Type0, and
ONE arbitrary fixed constant Hom target T : ModuleCat.{u} Q is unchanged.

This finite port uses actual046 D/Hc and the independent-space/target
TopPair.singularCohomologyFunctor directly, NOT old033/012 SAME-u wrappers.
The actual pair iso goes X-support -> Y-image-support. Its opposite
cohomology iso theta goes D_Y(image K) -> D_X(K), so eta=theta.symm.
The resulting Hc iso hom goes HcX -> HcY, inverse to contravariant pullback.

Empty spaces/compacts and every n survive. No T2, LC, nonempty, isometry,
orientation/sign, caller Final/IsIso/HasColimit or vanishing premise is
added. Transport between DIFFERENT space universes is not supplied here.
No native varying-local-system, cap comparison, PD or FullContract claim.
Original033/012/064 sources are unchanged. Actual elaboration, instances,
generated ALLowners and native binding are UNKNOWN; formal credit0.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261114.SmallBaseTargetCompactSupportHomeomorphism074

open Set CategoryTheory CategoryTheory.Limits TopologicalSpace
open KnotHolonomy.Geometry.SurfaceHomology CompactSupportCohomology064
open SmallBaseTargetCompactSupportCohomology074

universe u
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The actual compact-image functor, not a chosen replacement index. -/
def compactPushFunctor (e : X ≃ₜ Y) : Compacts X ⥤ Compacts Y :=
  (show Monotone (fun K : Compacts X => Compacts.map e e.continuous K) from by
    intro K L hKL
    change e '' (K : Set X) ⊆ e '' (L : Set X)
    exact Set.image_mono hKL).functor

/-- Existing filtered-Final receiver: inverse compact witnesses h1, and
actual preorder thinness witnesses h2. Empty spaces/compacts are included. -/
theorem compactPushFunctor_final (e : X ≃ₜ Y) : (compactPushFunctor e).Final := by
  letI : IsFilteredOrEmpty (Compacts X) :=
    CategoryTheory.isFilteredOrEmpty_of_semilatticeSup (Compacts X)
  apply Functor.final_of_exists_of_isFiltered (compactPushFunctor e)
  · intro L
    refine ⟨(Compacts.equiv e).symm L, ⟨homOfLE ?_⟩⟩
    change L ≤ Compacts.equiv e ((Compacts.equiv e).symm L)
    simpa only [Equiv.apply_symm_apply] using (le_refl L)
  · intro L K s s'
    exact ⟨K, 𝟙 K, Subsingleton.elim _ _⟩

/-- eta_K is the inverse of the ACTUAL cohomology pullback induced by the
actual complement pair homeomorphism. Its naturality is derived, not input. -/
def targetSupportCohomologyHomeomorphNatIso (e : X ≃ₜ Y)
    (T : ModuleCat.{u} ℚ) (n : ℕ) :
    targetSupportCohomologyDiagram (X := X) T n ≅
      compactPushFunctor e ⋙ targetSupportCohomologyDiagram (X := Y) T n := by
  let cohom : TopPair.{0}ᵒᵖ ⥤ ModuleCat.{u} ℚ :=
    TopPair.singularCohomologyFunctor rationalCoefficient.{u} ℚ T n
  have himage (K : Compacts X) (x : X) :
      x ∈ (K : Set X)ᶜ ↔ x ∈ e ⁻¹' (((compactPushFunctor e).obj K : Set Y)ᶜ) := by
    change x ∉ (K : Set X) ↔ e x ∉ e '' (K : Set X)
    constructor
    · intro hx ⟨x', hx', heq⟩
      exact hx ((e.injective heq) ▸ hx')
    · intro hx hxK
      exact hx ⟨x, hxK, rfl⟩
  let p (K : Compacts X) :
      supportPair K ≅ supportPair ((compactPushFunctor e).obj K) :=
    TopPair.ofSubsetIso (X := TopCat.of X) (Y := TopCat.of Y) e (himage K)
  let theta :
      compactPushFunctor e ⋙ targetSupportCohomologyDiagram (X := Y) T n ≅
        targetSupportCohomologyDiagram (X := X) T n :=
    NatIso.ofComponents (fun K => cohom.mapIso (p K).op) (by
      intro K L f
      have hpair :
          (p L).hom ≫ supportPairMap (leOfHom ((compactPushFunctor e).map f)) =
            supportPairMap (leOfHom f) ≫ (p K).hom := by
        dsimp only [p, TopPair.ofSubsetIso_hom, supportPairMap]
        apply TopPair.ofSubsetMap_comp_ofSubsetMap_eq
        simp only [Category.comp_id, Category.id_comp]
      change TopPair.singularCohomologyMap
          (R := rationalCoefficient.{u}) (k := ℚ) (M := T)
          (supportPairMap (leOfHom ((compactPushFunctor e).map f))) n ≫
            TopPair.singularCohomologyMap
              (R := rationalCoefficient.{u}) (k := ℚ) (M := T) (p L).hom n =
          TopPair.singularCohomologyMap
              (R := rationalCoefficient.{u}) (k := ℚ) (M := T) (p K).hom n ≫
            TopPair.singularCohomologyMap
              (R := rationalCoefficient.{u}) (k := ℚ) (M := T)
              (supportPairMap (leOfHom f)) n
      simpa only [TopPair.singularCohomologyMap_comp] using
        congrArg
          (fun g : supportPair L ⟶ supportPair ((compactPushFunctor e).obj K) =>
            TopPair.singularCohomologyMap
              (R := rationalCoefficient.{u}) (k := ℚ) (M := T) g n)
          hpair)
  exact theta.symm

/-- Existing isoOfNatIso then existing Final.colimitIso, on SAME046 D_T.
The hom is HcX -> HcY; no scalar object or subtype is silently retagged. -/
def targetCompactSupportHomeomorphIso (e : X ≃ₜ Y)
    (T : ModuleCat.{u} ℚ) (n : ℕ) :
    targetCompactSupportCohomology X T n ≅ targetCompactSupportCohomology Y T n := by
  letI : (compactPushFunctor e).Final := compactPushFunctor_final e
  exact HasColimit.isoOfNatIso (targetSupportCohomologyHomeomorphNatIso e T n) ≪≫
    Functor.Final.colimitIso (compactPushFunctor e)
      (targetSupportCohomologyDiagram (X := Y) T n)

/-- Actual046 coprojection readback. eta.hom.app K is theta_K.inv, i.e.
cohomology of the inverse actual complement pair homeomorphism, not theta_K.hom. -/
theorem targetCompactSupportHomeomorphIso_ι_hom (e : X ≃ₜ Y)
    (T : ModuleCat.{u} ℚ) (n : ℕ) (K : Compacts X) :
    targetSupportClassToColimit T n K ≫ (targetCompactSupportHomeomorphIso e T n).hom =
      (targetSupportCohomologyHomeomorphNatIso e T n).hom.app K ≫
        targetSupportClassToColimit T n ((compactPushFunctor e).obj K) := by
  letI : (compactPushFunctor e).Final := compactPushFunctor_final e
  change colimit.ι (targetSupportCohomologyDiagram (X := X) T n) K ≫
      ((HasColimit.isoOfNatIso (targetSupportCohomologyHomeomorphNatIso e T n)).hom ≫
        (Functor.Final.colimitIso (compactPushFunctor e)
          (targetSupportCohomologyDiagram (X := Y) T n)).hom) =
      (targetSupportCohomologyHomeomorphNatIso e T n).hom.app K ≫
        colimit.ι (targetSupportCohomologyDiagram (X := Y) T n)
          ((compactPushFunctor e).obj K)
  rw [← Category.assoc, HasColimit.ι_isoOfNatIso_hom, Category.assoc,
    Functor.Final.ι_colimitIso_hom]

end KnotHolonomy.ContractRevision20261114.SmallBaseTargetCompactSupportHomeomorphism074
