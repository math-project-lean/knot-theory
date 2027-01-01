import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06OriginalIntegralLiftRationalConnecting
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualSignedBoundaryNeighborhood
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PrimitiveCutIntegralLES
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 GC01 GC02 DG01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
theorem actualCap_originalCutRationalConnectingAndFace (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    let B := actualBoundary x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
      ∃ Gen : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn) DoubleCoordinates,
      ProducedGeneratorOrientationLaws x d n hn Gen (actualGC01Data x d n hn).atlas ∧
      ∀ p : B, ∃ (r : ℝ),0 < r ∧ ∃ (f : C(V 3,B)) (G : C(V 4,CapFilledCarrier x d n)),
        f 0 = p ∧ (∀ y,chartAt Raw3 p (f y) = chartAt Raw3 p p + r • tanCube y) ∧
        (∀ y,G y = γ ((f (tangentialProjection y)).val,inwardTime ε y)) ∧
        (∀ y,y 3 = -1 → G y = (f (tangentialProjection y)).val) ∧
        (∀ y,Gen (.inr p) (inclusion B true (G y)) = (chartAt Raw3 p p + r • tanCube (tangentialProjection y),inwardTime ε y)) ∧
        let g := capShellMaps B G
        ∃ (C : Set (ActualAuxiliaryDouble x d n hn)),IsCompact C ∧ C ⊆ range (inclusion B true) ∧
            p.val ∈ interior ((inclusion B true) ⁻¹' C) ∧ shellSet g ⊆ Cᶜ ∧
            let β := signInteger (SC09.outwardBoundarySign x d n hn p (chartAt Raw3 p p))
            let D := cutDenom B ((inclusion B true) ⁻¹' C)
            let a := boundaryInCut B ((inclusion B true) ⁻¹' C) p
            let Q := ((integralRelativeChainSequence ({a} : Set D)ᶜ).g.f 3).hom
            ∃ (v : (integralRelativeChains D).cycles 4) (w : (integralSingularChains D).cycles 3),
            ((integralRelativeChains D).iCycles 4).hom v = ((integralRelativeChainSequence D).g.f 4).hom (β • ((integralSingularChainMap G).f 4).hom fourActual) ∧
            ((TopPair.ofSubset (X:=TopCat.of (CapFilledCarrier x d n)) D).singularHomologyδ DG01.coeff 4 3 rfl).hom
              ((DG01.RationalCap.integerToRationalRelativeH D 4).hom (((integralRelativeChains D).homologyπ 4).hom v)) =
              ((DG01.RationalCap.awQChains (TopCat.of D)).homologyπ 3).hom
                (rationalCycleFromIntegral (DG01.RationalCap.basisCoefficientChain D) 3 w) ∧
            Q (((integralSingularChains D).iCycles 3).hom w) =
              β • Q (((integralSingularChainMap (boundaryClockIntoCut B C f)).f 3).hom (cubeChain 3 threeOriginal)) := by
  let B := actualBoundary x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  dsimp only
  obtain ⟨ε,he,γ,Gen,laws,cover⟩ := actualCap_boundaryNeighborhoodSignedCube x d n hn
  refine ⟨ε,he,γ,Gen,laws,?_⟩;intro p
  obtain ⟨r,hr,f,G,f0,fc,gv,bot,clock,C,cc,sub,ins,avoid,_,_⟩ := cover p
  let β := signInteger (SC09.outwardBoundarySign x d n hn p (chartAt Raw3 p p))
  have hb : ∀ y,y 3 = -1 → G y ∈ B := fun y hy => (bot y hy) ▸ (f _).property
  have inside : p.val ∈ ((inclusion B true) ⁻¹' C) := interior_subset ins
  obtain ⟨v,w,hv,hw,hδ⟩ := signedHalf_integralCutLES B G C hb avoid β
  refine ⟨r,hr,f,G,f0,fc,gv,bot,clock,C,cc,sub,ins,avoid,v,w,hv,?_,?_⟩
  · apply rationalizedIntegralLift_connects _ v w _ hv.symm
    rw [hw,map_zsmul,map_zsmul]
    exact congrArg (fun z => β • z) (halfBoundary_chainFormula B G C hb avoid)

  rw [hw,map_zsmul]
  exact congrArg (fun k => β • k) (halfBoundary_at_originalPoint B G C hb avoid p inside f bot)
#print axioms actualCap_originalCutRationalConnectingAndFace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
