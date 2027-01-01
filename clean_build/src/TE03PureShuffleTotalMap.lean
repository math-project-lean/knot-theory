import TE03PureAWTotalGraded
import TE03PureShuffleTensor

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped DirectSum TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

/-- The actual bidegree shuffle reindexed only on its output grade. -/
def shuffleBidegreeAtGrade (X Y : TopCat.{0}) (n : ℕ) (b : Bidegree n) :
    awTarget X Y b.1.1 b.1.2 ⟶ (chainComplexQ (actualProduct X Y)).X n :=
  actualShuffleBidegree X Y b.1.1 b.1.2 ≫
    eqToHom (congrArg (chainComplexQ (actualProduct X Y)).X b.property)

/-- The actual linear shuffle on the same tensor direct sum used by
the original AW construction, with the literal product complex as output. -/
def shuffleTotalMap (X Y : TopCat.{0}) (n : ℕ) :
    awTotal X Y n ⟶ (chainComplexQ (actualProduct X Y)).X n :=
  ModuleCat.ofHom (DirectSum.toModule ℚ (Bidegree n)
    ((chainComplexQ (actualProduct X Y)).X n)
    (fun b : Bidegree n => (shuffleBidegreeAtGrade X Y n b).hom))

theorem shuffleTotalMap_lof (X Y : TopCat.{0}) (n : ℕ)
    (b : Bidegree n) (z : awSummand X Y b) :
    shuffleTotalMap X Y n
        (DirectSum.lof ℚ (Bidegree n) (fun c : Bidegree n => awSummand X Y c) b z) =
      shuffleBidegreeAtGrade X Y n b z := by
  change DirectSum.toModule ℚ (Bidegree n) ((chainComplexQ (actualProduct X Y)).X n)
      (fun c : Bidegree n => (shuffleBidegreeAtGrade X Y n c).hom)
      (DirectSum.lof ℚ (Bidegree n) (fun c : Bidegree n => awSummand X Y c) b z) =
    (shuffleBidegreeAtGrade X Y n b).hom z
  exact DirectSum.toModule_lof ℚ b z

/-- The same summand readback as an equality of actual linear morphisms. -/
theorem shuffleTotalMap_inclusion (X Y : TopCat.{0}) (n : ℕ) (b : Bidegree n) :
    ModuleCat.ofHom (awTotalInclusion X Y n b) ≫ shuffleTotalMap X Y n =
      shuffleBidegreeAtGrade X Y n b := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact shuffleTotalMap_lof X Y n b z

theorem shuffleBidegreeAtGrade_canonical (X Y : TopCat.{0}) (p q : ℕ) :
    shuffleBidegreeAtGrade X Y (p + q) ⟨(p, q), rfl⟩ = actualShuffleBidegree X Y p q := by
  change actualShuffleBidegree X Y p q ≫
      eqToHom (congrArg (chainComplexQ (actualProduct X Y)).X
        (rfl : p + q = p + q)) = actualShuffleBidegree X Y p q
  simp only [eqToHom_refl, Category.comp_id]

/-- The included original rational unit pair has exactly the original
signed shuffle as its image. The canonical bidegree leaves no cast. -/
theorem shuffleTotalMap_original_units (X Y : TopCat.{0}) (p q : ℕ)
    (a : originalSimplex X p) (b : originalSimplex Y q) :
    shuffleTotalMap X Y (p + q)
        (awTotalInclusion X Y (p + q) ⟨(p, q), rfl⟩
          (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b)) =
      shuffleAtUnits X Y a b := by
  calc
    _ = shuffleBidegreeAtGrade X Y (p + q) ⟨(p, q), rfl⟩
          (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b) :=
      shuffleTotalMap_lof X Y (p + q) ⟨(p, q), rfl⟩ _
    _ = _ := by
      rw [shuffleBidegreeAtGrade_canonical]
      exact actualShuffleBidegree_original_units X Y p q a b

#print axioms shuffleTotalMap_lof
#print axioms shuffleTotalMap_inclusion
#print axioms shuffleTotalMap_original_units
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
