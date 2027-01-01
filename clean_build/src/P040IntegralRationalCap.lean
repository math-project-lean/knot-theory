import P040IntegralRationalCochains

/-! The original integral CT06 front cap and the original rational AW
cap have the same faces and commute with literal coefficient change. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
open DG01 DG01.RationalCap P040DG05

lemma ct06_front_eq_aw : CT06OriginalFrontCap24.front = awFront 2 2 := by
  ext i
  fin_cases i <;> rfl

lemma ct06_back_eq_aw : CT06OriginalFrontCap24.back = awBack 2 2 := by
  ext i
  fin_cases i <;> rfl

lemma ct06_frontCap24_unit (Y : TopCat.{0}) (a : (intChains Y).X 2 ⟶ intCoef)
    (σ : simplex Y 4) :
    (CT06OriginalFrontCap24.frontCap24 ℤ (TopCat.toSSet.obj Y) a).hom (integralSimplexChain 4 σ) =
      (a.hom (integralSimplexChain 2 (awFaces Y 2 2 σ).1)).down •
        integralSimplexChain 2 (awFaces Y 2 2 σ).2 := by
  have h := ConcreteCategory.congr_hom
    (CT06OriginalFrontCap24.frontCap24_generator ℤ (TopCat.toSSet.obj Y) a σ)
    (ULift.up (1:ℤ))
  rw [ct06_front_eq_aw,ct06_back_eq_aw] at h
  change (CT06OriginalFrontCap24.frontCap24 ℤ (TopCat.toSSet.obj Y) a).hom (integralSimplexChain 4 σ) =
    ((TopCat.toSSet.obj Y).ιChainComplex (R:=intCoef) (awFaces Y 2 2 σ).2).hom
      ((a.hom (integralSimplexChain 2 (awFaces Y 2 2 σ).1)).down • (ULift.up (1:ℤ))) at h
  have hs := ((TopCat.toSSet.obj Y).ιChainComplex (R:=intCoef)
    (awFaces Y 2 2 σ).2).hom.map_smul
      ((a.hom (integralSimplexChain 2 (awFaces Y 2 2 σ).1)).down) (ULift.up (1:ℤ))
  exact h.trans (hs.trans (int_smul_eq_zsmul
    (((TopCat.toSSet.obj Y).chainComplex intCoef).X 2).isModule _ _))

lemma ct06_frontCap24_coefficient (Y : TopCat.{0}) (a : (intChains Y).X 2 ⟶ intCoef)
    (c : (intChains Y).X 4) :
    (rationalAWChains Y 2 2 (rationalizeCochain Y 2 a)).hom (fromIntegerBasis 4 c) =
      fromIntegerBasis 2 ((CT06OriginalFrontCap24.frontCap24 ℤ (TopCat.toSSet.obj Y) a).hom c) := by
  let f : (intChains Y).X 4 →+ (awQChains Y).X 2 :=
    (rationalAWChains Y 2 2 (rationalizeCochain Y 2 a)).hom.toAddMonoidHom.comp (fromIntegerBasis 4)
  let g : (intChains Y).X 4 →+ (awQChains Y).X 2 :=
    (fromIntegerBasis 2).comp (CT06OriginalFrontCap24.frontCap24 ℤ (TopCat.toSSet.obj Y) a).hom.toAddMonoidHom
  have he : f = g := by
    apply integerBasis_ext
    intro σ
    change (rationalAWChains Y 2 2 (rationalizeCochain Y 2 a)).hom
      (fromIntegerBasis 4 (integralSimplexChain 4 σ)) =
      fromIntegerBasis 2 ((CT06OriginalFrontCap24.frontCap24 ℤ (TopCat.toSSet.obj Y) a).hom (integralSimplexChain 4 σ))
    rw [fromIntegerBasis_simplex,cap_unitQ,rationalizeCochain_unit,ct06_frontCap24_unit,map_zsmul,fromIntegerBasis_simplex]
    exact Int.cast_smul_eq_zsmul ℚ _ _
  exact congrArg (fun u => u c) he

lemma scalarOnUnit (k : Type) [CommRing k]
    (f : CT06OriginalFrontCap24.coef k ⟶ CT06OriginalFrontCap24.coef k) :
    f = ModuleCat.ofHom ((f.hom (ULift.up (1:k))).down • LinearMap.id) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change f.hom v = (f.hom (ULift.up (1:k))).down • v
  have hv : v = v.down • (ULift.up (1:k) : CT06OriginalFrontCap24.coef k) := by ext; simp
  rw [hv]
  simp only [map_smul]
  apply ULift.ext
  change v.down * (f.hom (ULift.up (1:k))).down =
    (f.hom (ULift.up (1:k))).down * (v.down * 1)
  simp [mul_comm]

lemma ct06_capFaces_front (k : Type) [CommRing k] (X : SSet.{0})
    (a : (X.chainComplex (CT06OriginalFrontCap24.coef k)).X 2 ⟶ CT06OriginalFrontCap24.coef k) :
    CT06Cap24Differential.capFaces k X CT06OriginalFrontCap24.front CT06OriginalFrontCap24.back a =
      CT06OriginalFrontCap24.frontCap24 k X a := by
  apply X.chainComplex_hom_ext
  intro σ
  rw [CT06OriginalFrontCap24.frontCap24_generator]
  simp only [CT06Cap24Differential.capFaces,SSet.ιChainComplex,Sigma.ι_comp_desc]
  rw [←Category.assoc]
  exact congrArg (fun f => f ≫ X.ιChainComplex
    (R:=CT06OriginalFrontCap24.coef k) (X.map CT06OriginalFrontCap24.back.op σ))
      (scalarOnUnit k ((X.ιChainComplex
        (R:=CT06OriginalFrontCap24.coef k) (X.map CT06OriginalFrontCap24.front.op σ)) ≫ a))

lemma ct06_relativeCap24_projection (P : TopPair.{0})
    (a : (CT06RelativeCap24Cycle.rel ℤ P).X 2 ⟶ intCoef) :
    (P.singularChainComplexπ intCoef).f 4 ≫ CT06OriginalFrontCap24.relativeCap24 ℤ P a =
      CT06OriginalFrontCap24.frontCap24 ℤ (TopCat.toSSet.obj P.right)
        ((P.singularChainComplexπ intCoef).f 2 ≫ a) := by
  rw [CT06RelativeCap24Cycle.nativeCap24_eq,CT06RelativeCap24Cycle.relativeFaces_proj,
    ct06_capFaces_front]
  rfl

#print axioms ct06_frontCap24_coefficient
#print axioms ct06_relativeCap24_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
