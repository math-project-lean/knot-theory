import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06OriginalCapAtBoundaryStar
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06SameStarOriginalOutwardPoint
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05 GC01 GC02 DG01.RationalCap
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
private theorem signedStarT2 {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ} {hn : 0<n} (T : GC01Data x d n hn) : T2Space (ActualAuxiliaryDouble x d n hn) := by
  have cert := T.certificate
  unfold ActualDoubleCertificate at cert
  dsimp only at cert
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hT,_⟩ := cert
  exact hT
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local notation "B" => actualBoundary x d n hn
local notation "Y" => ActualAuxiliaryDouble x d n hn
local notation "F" => range (inclusion (B) true)
set_option linter.defProp false
open DG01
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
def physicalBoundaryCubeRead (p : (B)) (f : C(V 3,(B))) (T : Set (Y)) (β : ℤ) (z : supportH 4 (F)) : Prop :=
  let D := cutDenom (B) ((GC01.inclusion (B) true) ⁻¹' T)
  let a := boundaryInCut (B) ((GC01.inclusion (B) true) ⁻¹' T) p
  let A := ({a} : Set D)ᶜ
  let Q := (qSubsetPair A).chainComplex coeff
  ∃ w : Q.cycles 3,(Q.iCycles 3).hom w = ((qSubsetπ A).f 3).hom (((basisCoefficientChain D).f 3).hom
    (β • ((integralSingularChainMap (boundaryClockIntoCut (B) T f)).f 3).hom (cubeChain 3 threeOriginal))) ∧
    (TopPair.singularHomologyMap (cutLocalInclusion (B) ((inclusion (B) true) ⁻¹' T) p) coeff 3).hom
    (((supportPair ({p} : Set (B))).singularHomologyπ coeff 3).hom (((actualCapPair x d n hn).singularHomologyδ coeff 4 3 rfl).hom ((clipToRelative x d n hn 4).hom z))) =
    (Q.homologyπ 3).hom w
theorem actualGlobalOutwardBoundaryRead :
    letI := actualBoundaryChartedSpace x d n hn
    letI := signedStarT2 (actualGC01Data x d n hn)
    ∃ (Gen : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (Y) DoubleCoordinates)
      (law : ProducedGeneratorOrientationLaws x d n hn Gen (actualGC01Data x d n hn).atlas)
      (i : (Y) → ActualDoubleGenerator x d n hn),
      let a := fun q : (Y) => convertChartModel tangentNormalSplit4.symm (signedNativePointChart (Gen (i q))
        (actualDoubleGeneratorCalibration x d n hn (i q) (Gen (i q) q)) (law.2.1 _ _))
      ∃ (ac : ∀ q,q ∈ (a q).source) (z : supportH 4 (F)),
        positiveReadback 4 (trueFourPointOrientation a ac) z ∧
        ∀ p : (B),∃ (r : ℝ),0<r ∧ ∃ (f : C(V 3,(B))) (G : C(V 4,CapFilledCarrier x d n)),
          f 0=p ∧ (∀ y,chartAt Raw3 p (f y) = chartAt Raw3 p p + r • tanCube y) ∧
          (∀ y,y 3= -1 → G y=(f (tangentialProjection y)).val) ∧
          let g := capShellMaps (B) G
        ∃ W : SignedCutWitness (F) g,p.val ∈ interior ((inclusion (B) true) ⁻¹' W.T) ∧
          physicalBoundaryCubeRead x d n hn p f W.T (signInteger (SC09.outwardBoundarySign x d n hn p (chartAt Raw3 p p))) z := by
  dsimp only
  letI := actualBoundaryChartedSpace x d n hn
  letI := signedStarT2 (actualGC01Data x d n hn)
  obtain ⟨Gen,law,i,ac,z,pos,pts⟩ := actualGlobalCapReadsOriginalBoundaryCube x d n hn
  refine ⟨Gen,law,i,ac,z,pos,?_⟩; intro p
  obtain ⟨r,hr,f,G,f0,coords,bot,W,inside,hz⟩ := pts p
  exact ⟨r,hr,f,G,f0,coords,bot,W,inside,originalOutwardPointFromSameCut x d n hn G W.T W.cf _ p f bot inside W.glue W.avoid z hz⟩
#print axioms actualGlobalOutwardBoundaryRead
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
