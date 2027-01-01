import KnotHolonomy.ContractRevision20261109.SourceIntegerRationalComplexCycles001

/-! The actual integer-to-rational map commutes with the connecting map.
The proof uses literal lifted chains in the two short exact sequences,
not a new tensor exactness or coefficient-normalization assumption. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261109.SourceIntegerRationalConnecting001
open SourceIntegerRationalChain001 SourceRationalRestrictionHomology001
open SourceIntegerRationalHomology001 SourceIntegerRationalRelativeChain001
open SourceIntegerRationalComplexCycles001
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
universe u

theorem coefficientComplexConnecting
    {SZ : ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ)}
    {SQ : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ)}
    (hZ : SZ.ShortExact) (hQ : SQ.ShortExact)
    (J₁ : SZ.X₁ ⟶ restrictedComplex SQ.X₁)
    (J₂ : SZ.X₂ ⟶ restrictedComplex SQ.X₂)
    (J₃ : SZ.X₃ ⟶ restrictedComplex SQ.X₃)
    (hf : SZ.f ≫ J₂=J₁ ≫ rationalRestrictionChainFunctor.map SQ.f)
    (hg : SZ.g ≫ J₃=J₂ ≫ rationalRestrictionChainFunctor.map SQ.g)
    (n m : ℕ) (hnm : m+1=n) :
    hZ.δ n m hnm ≫ coefficientComplexHomology J₁ m=
      coefficientComplexHomology J₃ n ≫ rationalRestriction.map (hQ.δ n m hnm) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨z₁,hz₁⟩:=HomologicalComplex.moduleCat_homologyπ_surjective SZ.X₁ m
    ((hZ.δ n m hnm).hom x)
  obtain ⟨x₂,z₃,hd,hgZ,hz₃⟩:=hZ.moduleCat_exists_d_eq_of_δ_eq n m hnm x z₁ hz₁.symm
  have hfApply : (J₂.f m).hom ((SZ.f.f m).hom ((SZ.X₁.iCycles m).hom z₁))=
      (SQ.f.f m).hom ((J₁.f m).hom ((SZ.X₁.iCycles m).hom z₁)) :=
    congrArg (fun f=>(f.f m).hom ((SZ.X₁.iCycles m).hom z₁)) hf
  have hgApply : (J₃.f n).hom ((SZ.g.f n).hom x₂)=
      (SQ.g.f n).hom ((J₂.f n).hom x₂) :=
    congrArg (fun f=>(f.f n).hom x₂) hg
  have hdApply : (SQ.X₂.d n m).hom ((J₂.f n).hom x₂)=
      (J₂.f m).hom ((SZ.X₂.d n m).hom x₂) :=
    congrArg (fun f=>f.hom x₂) (J₂.comm n m)
  have hLift : (SQ.g.f n).hom ((J₂.f n).hom x₂)=
      (SQ.X₃.iCycles n).hom ((coefficientComplexCycles J₃ n).hom z₃) := by
    rw [coefficientComplexCycles_i_apply,←hgApply,hgZ]
  have hBoundary : (SQ.f.f m).hom
      ((SQ.X₁.iCycles m).hom ((coefficientComplexCycles J₁ m).hom z₁))=
      (SQ.X₂.d n m).hom ((J₂.f n).hom x₂) := by
    rw [coefficientComplexCycles_i_apply,←hfApply,hdApply,hd]
  have hδ:=hQ.moduleCat_δ_homologyπ n m hnm
    ((coefficientComplexCycles J₃ n).hom z₃) ((J₂.f n).hom x₂) hLift
    ((coefficientComplexCycles J₁ m).hom z₁) hBoundary
  rw [coefficientComplexCycles_π_apply,coefficientComplexCycles_π_apply,hz₃,hz₁] at hδ
  exact hδ.symm

@[reassoc] theorem integerRationalRelativeHomologyMap_δ (P : TopPair.{u})
    (n m : ℕ) (hnm : m+1=n) :
    P.singularHomologyδ integerCoefficient n m hnm ≫
        integerRationalHomologyMap (TopCat.toSSet.obj P.snd) m=
      integerRationalRelativeHomologyMap P n ≫
        rationalRestriction.map (P.singularHomologyδ rationalCoefficient n m hnm) := by
  exact coefficientComplexConnecting
    (P.shortExact_singularChainComplexShortComplex integerCoefficient)
    (P.shortExact_singularChainComplexShortComplex rationalCoefficient)
    (integerRationalChainMap (TopCat.toSSet.obj P.snd))
    (integerRationalChainMap (TopCat.toSSet.obj P.fst))
    (integerRationalRelativeChainMap P)
    (integerRationalChainMap_naturality (TopCat.toSSet.map P.map))
    (integerRationalRelativeChainMap_π P) n m hnm

#print axioms coefficientComplexConnecting
#print axioms integerRationalRelativeHomologyMap_δ
end KnotHolonomy.ContractRevision20261109.SourceIntegerRationalConnecting001
