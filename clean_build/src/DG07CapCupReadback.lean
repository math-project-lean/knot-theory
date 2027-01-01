import DG07CapKronecker

/-! The literal rational AW cap followed by a complex-valued cochain is
the original scalar AW cup. This readback applies in every pair of degrees,
including the normalized Thom/product-fundamental degree-four by four case. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
open DG01 DG01.RationalCap SC20Actual SC22 SC24

theorem rationalAW_complexCup (Y : TopCat.{0}) (p q : ℕ)
    (a : (awQChains Y).X p ⟶ DG01.coeff)
    (b : Cochain (TopCat.toSSet.obj Y) q) :
    rationalAWChains Y p q a ≫ b =
      awCup (TopCat.toSSet.obj Y) p q (rationalValueCochain Y p a) b := by
  apply (TopCat.toSSet.obj Y).chainComplex_hom_ext
  intro s
  rw [← Category.assoc]
  change ((TopCat.toSSet.obj Y).ιChainComplex s ≫ rationalAWChains Y p q a) ≫ _ = _
  rw [rationalAWChains, SSet.ιChainComplex, Sigma.ι_desc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  have hr : r = r.down • (ULift.up (1 : ℚ) : DG01.coeff) := by ext; simp
  rw [hr, map_smul, map_smul]
  congr 1
  change b.hom
      (((TopCat.toSSet.obj Y).ιChainComplex (R := DG01.coeff) (awFaces Y p q s).2).hom
        (a.hom (((TopCat.toSSet.obj Y).ιChainComplex (R := DG01.coeff) (awFaces Y p q s).1).hom
          (ULift.up (1 : ℚ))))) = _
  have hs (v : DG01.coeff) : v = v.down • (ULift.up (1 : ℚ) : DG01.coeff) := by ext; simp
  rw [hs (a.hom _), map_smul, map_smul]
  change _ = simplexValue (TopCat.toSSet.obj Y) (p+q)
    (awCup (TopCat.toSSet.obj Y) p q (rationalValueCochain Y p a) b) s
  calc
    _ = simplexValue (TopCat.toSSet.obj Y) p (rationalValueCochain Y p a)
          (front (TopCat.toSSet.obj Y) p q s) *
        simplexValue (TopCat.toSSet.obj Y) q b (back (TopCat.toSSet.obj Y) p q s) := by rfl
    _ = _ := (awCup_simplex (TopCat.toSSet.obj Y) p q
      (rationalValueCochain Y p a) b s).symm

theorem rationalAW_complexCup_evaluation (Y : TopCat.{0}) (p q : ℕ)
    (a : (awQChains Y).X p ⟶ DG01.coeff)
    (b : Cochain (TopCat.toSSet.obj Y) q) (z : (awQChains Y).X (p+q)) :
    (awCup (TopCat.toSSet.obj Y) p q (rationalValueCochain Y p a) b).hom z =
      b.hom ((rationalAWChains Y p q a).hom z) :=
  (ConcreteCategory.congr_hom (rationalAW_complexCup Y p q a b) z).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
