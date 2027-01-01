import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PhysicalBoundaryFaceInRationalPointHomology
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06RationalOutwardOnChosenStar
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.defProp false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 GC01 PD05 DG01 DG01.RationalCap
variable {X : Type} [TopologicalSpace X] (B : Set X) (G : C(V 4,X)) (T : Set (GC01.Double B))
local notation "D" => cutDenom B ((GC01.inclusion B true) ⁻¹' T)
theorem rationalSignedPointOnStar (β : ℤ) (p : B) (f : C(V 3,B))
    (bot : ∀ y,y 3= -1 → G y = (f (tangentialProjection y)).val)
    (inside : p.val ∈ interior ((GC01.inclusion B true) ⁻¹' T)) (avoid : shellSet (capShellMaps B G) ⊆ Tᶜ) :
    let P := TopPair.ofSubset (X:=TopCat.of X) (D)
    let a := boundaryInCut B ((GC01.inclusion B true) ⁻¹' T) p
    let A := ({a} : Set (D))ᶜ
    let Q := (qSubsetPair A).chainComplex coeff
    ∃ (v : (integralRelativeChains (D)).cycles 4) (w : Q.cycles 3),
      ((integralRelativeChains (D)).iCycles 4).hom v = capProjChain B G T β ∧
      (Q.iCycles 3).hom w = ((qSubsetπ A).f 3).hom (((basisCoefficientChain (D)).f 3).hom
        (β • ((integralSingularChainMap (boundaryClockIntoCut B T f)).f 3).hom (cubeChain 3 threeOriginal))) ∧
      ((TopPair.ofSubset (X:=TopCat.of (D)) A).singularHomologyπ coeff 3).hom
        ((P.singularHomologyδ coeff 4 3 rfl).hom ((integerToRationalRelativeH (D) 4).hom (((integralRelativeChains (D)).homologyπ 4).hom v))) =
        (Q.homologyπ 3).hom w := by
  dsimp only
  obtain ⟨v,w,hv,hδ,hw⟩ := originalRationalOutwardOnSelectedCut B G T β p f bot inside avoid
  let a := boundaryInCut B ((GC01.inclusion B true) ⁻¹' T) p
  let A := ({a} : Set (D))ᶜ
  let b := ((integralSingularChainMap (boundaryClockIntoCut B T f)).f 3).hom (cubeChain 3 threeOriginal)
  have repr : ((integralRelativeChainSequence A).g.f 3).hom (((integralSingularChains (D)).iCycles 3).hom w) =
      ((integralRelativeChainSequence A).g.f 3).hom (β • b) := by rw [map_zsmul];exact hw
  obtain ⟨w',iw',classw'⟩ := rationalPointReadOfIntegralFace A 3 w (β • b) repr
  exact ⟨v,w',hv,iw',(congrArg ((TopPair.ofSubset (X:=TopCat.of (D)) A).singularHomologyπ coeff 3).hom hδ).trans classw'⟩
#print axioms rationalSignedPointOnStar
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
