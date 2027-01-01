import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06AbsoluteDoubleConsumesOutwardCap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualDoubleCofinalSeparators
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
theorem censusCapT2 {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ} {hn : 0<n} (T : GC01Data x d n hn) : T2Space (ActualAuxiliaryDouble x d n hn) := by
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
def PhysicalCapAndDouble : Prop :=
    letI := actualBoundaryChartedSpace x d n hn
    letI := censusCapT2 (actualGC01Data x d n hn)
    ∃ (Gen : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (Y) DoubleCoordinates)
      (law : ProducedGeneratorOrientationLaws x d n hn Gen (actualGC01Data x d n hn).atlas)
      (i : (Y) → ActualDoubleGenerator x d n hn),
      let a := fun q : (Y) => convertChartModel tangentNormalSplit4.symm (signedNativePointChart (Gen (i q))
        (actualDoubleGeneratorCalibration x d n hn (i q) (Gen (i q) q)) (law.2.1 _ _))
      ∃ (ac : ∀ q,q ∈ (a q).source) (v : AbsoluteH (Y) 4),
        let z := (absoluteRestriction (Y) 4 (F)).hom v
        positiveReadback 4 (trueFourPointOrientation a ac) ((absoluteToUnivSupport (Y) 4).hom.hom v) ∧
        positiveReadback 4 (trueFourPointOrientation a ac) z ∧
        CofinalSignedHulls 4 (F) (trueFourPointOrientation a ac) ∧
        CofinalSignedHulls 4 (Set.univ : Set (Y)) (trueFourPointOrientation a ac) ∧
        ∀ p : (B),∃ (r : ℝ),0<r ∧ ∃ (f : C(V 3,(B))) (G : C(V 4,CapFilledCarrier x d n)),
          f 0=p ∧ (∀ y,chartAt Raw3 p (f y) = chartAt Raw3 p p + r • tanCube y) ∧
          (∀ y,y 3= -1 → G y=(f (tangentialProjection y)).val) ∧
          let g := capShellMaps (B) G
        ∃ W : SignedCutWitness (F) g,p.val ∈ interior ((inclusion (B) true) ⁻¹' W.T) ∧
          physicalBoundaryCubeRead x d n hn p f W.T (signInteger (SC09.outwardBoundarySign x d n hn p (chartAt Raw3 p p))) z
theorem actual_physicalCapAndDouble : PhysicalCapAndDouble x d n hn := by
  unfold PhysicalCapAndDouble
  dsimp only
  letI := actualBoundaryChartedSpace x d n hn
  letI := censusCapT2 (actualGC01Data x d n hn)
  obtain ⟨Gen,law,i,ac,v,pos,clip,out⟩ := actualDouble_to_originalCap_outward x d n hn
  obtain ⟨sepF,sepD⟩ := actualDouble_capAndWholeSeparating x d n hn
  exact ⟨Gen,law,i,ac,v,pos,clip,cofinalFromActualPositive _ _ clip sepF,cofinalFromActualPositive _ _ pos sepD,out⟩
#print axioms actual_physicalCapAndDouble
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
