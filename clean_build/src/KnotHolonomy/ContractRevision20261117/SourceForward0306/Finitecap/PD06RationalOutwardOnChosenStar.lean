import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualBoundaryRationalHalfCube
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06UpperCutPairCoefficientSquare
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05 DG01 DG01.RationalCap
open GC01 GC02
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
variable {X : Type} [TopologicalSpace X] (B : Set X) (G : C(V 4,X)) (T : Set (GC01.Double B))
local notation "D" => cutDenom B ((GC01.inclusion B true) ⁻¹' T)
theorem originalRationalOutwardOnSelectedCut (β : ℤ) (p : B)
    (f : C(V 3,B)) (bot : ∀ y,y 3= -1 → G y = (f (tangentialProjection y)).val)
    (inside : p.val ∈ interior ((GC01.inclusion B true) ⁻¹' T)) (avoid : shellSet (capShellMaps B G) ⊆ Tᶜ) :
    let P := TopPair.ofSubset (X:=TopCat.of X) (D)
    let a := boundaryInCut B ((GC01.inclusion B true) ⁻¹' T) p
    let Q := ((integralRelativeChainSequence ({a} : Set (D))ᶜ).g.f 3).hom
    ∃ (v : (integralRelativeChains (D)).cycles 4) (w : (integralSingularChains (D)).cycles 3),
      ((integralRelativeChains (D)).iCycles 4).hom v = capProjChain B G T β ∧
      (P.singularHomologyδ coeff 4 3 rfl).hom ((integerToRationalRelativeH (D) 4).hom (((integralRelativeChains (D)).homologyπ 4).hom v)) =
        ((awQChains (TopCat.of (D))).homologyπ 3).hom (rationalCycleFromIntegral (basisCoefficientChain (D)) 3 w) ∧
      Q (((integralSingularChains (D)).iCycles 3).hom w) =
        β • Q (((integralSingularChainMap (boundaryClockIntoCut B T f)).f 3).hom (cubeChain 3 threeOriginal)) := by
  dsimp only
  have hb (y : V 4) (hy : y 3= -1) : G y ∈ B := (bot y hy) ▸ (f _).property
  obtain ⟨v,w,hv,hw,_⟩ := signedHalf_integralCutLES B G T hb avoid β
  refine ⟨v,w,hv,?_,?_⟩
  · apply rationalizedIntegralLift_connects _ v w _ hv.symm
    rw [hw,map_zsmul,map_zsmul]
    exact congrArg (fun z => β • z) (halfBoundary_chainFormula B G T hb avoid)
  · rw [hw,map_zsmul]
    exact congrArg (fun z => β • z) (halfBoundary_at_originalPoint B G T hb avoid p (show p.val ∈ (GC01.inclusion B true) ⁻¹' T from interior_subset inside) f bot)
#print axioms originalRationalOutwardOnSelectedCut
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
