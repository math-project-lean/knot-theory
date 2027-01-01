import PD031024AmbientComparisonV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap
variable (Y : TopCat.{0}) (A B : Set Y)
/-- The actual ambient-identity comparison, not a chain isomorphism. -/
def publicUnionComparison : unionSmallPair Y A B ⟶ fullUnionPair Y A B :=
  (ambientPairIso Y A B).inv ≫ internalComparison Y A B

theorem publicUnionComparison_right : (publicUnionComparison Y A B).right = 𝟙 _ := by
  rfl

theorem publicUnionComparison_π :
    (unionSmallPair Y A B).chainComplexπ coeff ≫
      SSetPair.chainComplexMap (publicUnionComparison Y A B) coeff =
        (fullUnionPair Y A B).chainComplexπ coeff := by
  have h := SSetPair.chainComplexπ_naturality coeff (publicUnionComparison Y A B)
  rw [publicUnionComparison_right] at h
  change SSet.chainComplexMap (𝟙 (fullUnionPair Y A B).right) coeff ≫
    (fullUnionPair Y A B).chainComplexπ coeff =
      (unionSmallPair Y A B).chainComplexπ coeff ≫
        SSetPair.chainComplexMap (publicUnionComparison Y A B) coeff at h
  have hid : SSet.chainComplexMap (𝟙 (fullUnionPair Y A B).right) coeff = 𝟙 _ :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff).map_id _
  rw [hid,Category.id_comp] at h
  exact h.symm

theorem publicUnionHomologyIso_hom (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    (publicUnionHomologyIso Y A B hA hB n).hom =
      HomologicalComplex.homologyMap
        (SSetPair.chainComplexMap (publicUnionComparison Y A B) coeff) n := by
  let F := (SSetPair.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n
  change F.map (ambientPairIso Y A B).inv ≫ F.map (internalComparison Y A B) =
    F.map ((ambientPairIso Y A B).inv ≫ internalComparison Y A B)
  exact (F.map_comp _ _).symm
/-- The actual public inverse is inverse on homology only, under the open pair hypothesis. -/
theorem public_inverse_then_comparison (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    (publicUnionHomologyIso Y A B hA hB n).inv ≫
      HomologicalComplex.homologyMap
        (SSetPair.chainComplexMap (publicUnionComparison Y A B) coeff) n = 𝟙 _ := by
  rw [← publicUnionHomologyIso_hom]
  exact (publicUnionHomologyIso Y A B hA hB n).inv_hom_id
#print axioms publicUnionComparison_π
#print axioms publicUnionHomologyIso_hom
#print axioms public_inverse_then_comparison
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
