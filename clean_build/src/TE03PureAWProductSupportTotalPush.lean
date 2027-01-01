import TE03PureAWProductSupportBidegree
import TE03PureShuffleTensorBoundaryInclusion

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped DirectSum

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

/-- The actual tensor pushforward on the already chosen total direct
sum. The same bidegree label is retained in the target. -/
def originalTotalTensorPush {X X' Y Y' : TopCat.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :
    awTotal X Y n ⟶ awTotal X' Y' n :=
  ModuleCat.ofHom
    (DirectSum.toModule ℚ (Bidegree n) (awTotal X' Y' n)
      (fun b : Bidegree n =>
        (awTotalInclusion X' Y' n b).comp (originalTensorPush f g b.1.1 b.1.2).hom))

/-- One actual inclusion is carried to the same actual target
inclusion after applying the original tensor pushforward. -/
theorem originalTotalTensorPush_inclusion {X X' Y Y' : TopCat.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ)
    (b : Bidegree n) (z : awSummand X Y b) :
    originalTotalTensorPush f g n (awTotalInclusion X Y n b z) =
      awTotalInclusion X' Y' n b (originalTensorPush f g b.1.1 b.1.2 z) := by
  change DirectSum.toModule ℚ (Bidegree n) (awTotal X' Y' n)
    (fun c : Bidegree n =>
      (awTotalInclusion X' Y' n c).comp (originalTensorPush f g c.1.1 c.1.2).hom)
    (awTotalInclusion X Y n b z) =
    ((awTotalInclusion X' Y' n b).comp (originalTensorPush f g b.1.1 b.1.2).hom) z
  exact DirectSum.toModule_lof ℚ b z

theorem originalTotalTensorPush_inclusion_hom {X X' Y Y' : TopCat.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) (b : Bidegree n) :
    ModuleCat.ofHom (awTotalInclusion X Y n b) ≫ originalTotalTensorPush f g n =
      originalTensorPush f g b.1.1 b.1.2 ≫ ModuleCat.ofHom (awTotalInclusion X' Y' n b) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact originalTotalTensorPush_inclusion f g n b z

/-- In the original ambient total sum, the corresponding coordinate
is exactly the tensor of the two factor chain pushforwards. -/
theorem originalTotalTensorPush_component {X X' Y Y' : TopCat.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ)
    (b : Bidegree n) (z : awTotal X Y n) :
    awTotalComponent X' Y' n b (originalTotalTensorPush f g n z) =
      originalTensorPush f g b.1.1 b.1.2 (awTotalComponent X Y n b z) := by
  have hf :
      (awTotalComponent X' Y' n b).comp (originalTotalTensorPush f g n).hom =
        (originalTensorPush f g b.1.1 b.1.2).hom.comp (awTotalComponent X Y n b) := by
    apply DirectSum.linearMap_ext ℚ
    intro c
    apply LinearMap.ext
    intro u
    change awTotalComponent X' Y' n b
      (originalTotalTensorPush f g n (awTotalInclusion X Y n c u)) =
      originalTensorPush f g b.1.1 b.1.2
        (awTotalComponent X Y n b (awTotalInclusion X Y n c u))
    rw [originalTotalTensorPush_inclusion]
    by_cases h : c = b
    · subst c
      rw [awTotalComponent_inclusion_same X' Y', awTotalComponent_inclusion_same X Y]
    · rw [awTotalComponent_inclusion_other X' Y' n c b h,
        awTotalComponent_inclusion_other X Y n c b h]
      exact (map_zero (originalTensorPush f g b.1.1 b.1.2).hom).symm
  exact congrArg (fun L : awTotal X Y n →ₗ[ℚ] awSummand X' Y' b => L z) hf

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
