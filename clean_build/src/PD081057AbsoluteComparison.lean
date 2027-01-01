import PD081057EmptyIdentityV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

theorem original_comparison_absolute_cap (Y : TopCat.{0}) (A : Set Y) (hA : IsOpen A)
    (p q : ℕ) (a : (relativeChains Y A).X p ⟶ coeff)
    (ha : (relativeChains Y A).d (p+1) p ≫ a = 0) :
    HomologicalComplex.homologyMap (originalEmptyComparisonV6 Y A) (p+q) ≫
      actualAbsoluteClassCap Y A hA p q (actualCoclass Y A p a ha) =
      smallHomologyCap Y A ∅ SC20.actual PD01Data.actual PD02Data.actual p a ha q ≫
        (originalAbsoluteOutputIso Y q).hom := by
  rw [original_empty_homology_transport, actualAbsoluteClassCap, actualClassCap_representative]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, publicHomologyCap_comparison]

/-- The actual public inverse comparison, after the literal empty-union transport. -/
theorem original_empty_homology_isIso (Y : TopCat.{0}) (A : Set Y) (hA : IsOpen A) (k : ℕ) :
    IsIso (HomologicalComplex.homologyMap (originalEmptyComparisonV6 Y A) k) := by
  rw [original_empty_homology_transport, ← publicUnionHomologyIso_hom Y A ∅ hA isOpen_empty k]
  infer_instance
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
