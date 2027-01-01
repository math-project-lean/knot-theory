import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01OriginalRelativeIntegralAW
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
open DG01 DG01.RationalCap
def pointCount (X : TopCat.{0}) : (awQChains X).X 0 ⟶ coeff :=
  Sigma.desc (fun _ : simplex X 0 => 𝟙 coeff)
theorem pointCount_simplex (X : TopCat.{0}) (s : simplex X 0) :
    (TopCat.toSSet.obj X).ιChainComplex s ≫ pointCount X = 𝟙 coeff := by
  simp [pointCount,SSet.ιChainComplex]
theorem awFront_identity (k : ℕ) : awFront k 0 = 𝟙 ⦋k⦌ := by ext i; rfl
theorem topCap_front (X : TopCat.{0}) (k : ℕ) (s : simplex X k) :
    (awFaces X k 0 s).1 = s := by
  change (TopCat.toSSet.obj X).map (awFront k 0).op s = s
  rw [awFront_identity]; exact ConcreteCategory.congr_hom ((TopCat.toSSet.obj X).map_id _) s
/-- Actual unnormalized top cap, followed by augmentation of zero chains, is
the very same rational top cochain on every chain, including each source cube. -/
theorem actual_top_cap_pointCount (X : TopCat.{0}) (k : ℕ) (a : (awQChains X).X k ⟶ coeff) :
    rationalAWChains X k 0 a ≫ pointCount X = a := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro σ
  rw [←Category.assoc,rationalAWChains_onSimplex,Category.assoc,Category.assoc,pointCount_simplex,
    Category.comp_id,topCap_front]
theorem pointCount_relative_top_cap (P : TopPair.{0}) (k : ℕ)
    (a : ((TopPair.toSSetPair.obj P).chainComplex coeff).X k ⟶ coeff) :
    relativeAWChains P k 0 a ≫ pointCount P.right = a := by
  letI := pairπ_epi P k
  apply (cancel_epi (pairπ P k)).mp
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (fun z : (awQChains P.right).X (k+0) ⟶ (awQChains P.right).X 0 =>
      z ≫ pointCount P.right) (relativeAWChains_π P k 0 a))).trans
        (actual_top_cap_pointCount P.right k (pairπ P k ≫ a))
#print axioms actual_top_cap_pointCount
#print axioms pointCount_relative_top_cap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
