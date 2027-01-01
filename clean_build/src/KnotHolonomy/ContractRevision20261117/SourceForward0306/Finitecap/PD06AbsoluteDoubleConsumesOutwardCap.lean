import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PinnedAbsoluteDoubleAndCap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualOriginalCapOutwardBoundaryRead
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
theorem actualDouble_to_originalCap_outward :
    letI := actualBoundaryChartedSpace x d n hn
    letI := signedStarT2 (actualGC01Data x d n hn)
    ∃ (Gen : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (Y) DoubleCoordinates)
      (law : ProducedGeneratorOrientationLaws x d n hn Gen (actualGC01Data x d n hn).atlas)
      (i : (Y) → ActualDoubleGenerator x d n hn),
      let a := fun q : (Y) => convertChartModel tangentNormalSplit4.symm (signedNativePointChart (Gen (i q))
        (actualDoubleGeneratorCalibration x d n hn (i q) (Gen (i q) q)) (law.2.1 _ _))
      ∃ (ac : ∀ q,q ∈ (a q).source) (v : AbsoluteH (Y) 4),
        let z := (absoluteRestriction (Y) 4 (F)).hom v
        positiveReadback 4 (trueFourPointOrientation a ac) ((absoluteToUnivSupport (Y) 4).hom.hom v) ∧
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
  obtain ⟨Gen,law,ε,he,allp⟩ := actualCap_labelledInteriorUnit x d n hn
  as_aux_lemma =>
    obtain ⟨_,_,_,_,_,stars⟩ := actualCap_pinnedGlobalSupportAndStars x d n hn () Gen law
    obtain ⟨i,hi,ac,v,full,pos⟩ := actualDouble_pinnedAbsoluteAndCap x d n hn () Gen law
    let z := (absoluteRestriction (Y) 4 (F)).hom v
    refine ⟨Gen,law,i,ac,v,full,pos,?_⟩;intro p
    as_aux_lemma =>
      obtain ⟨r,hr,f,G,zero,coords,collar,bot,clock,unit⟩ := allp p
      refine ⟨r,hr,f,G,zero,coords,bot,?_⟩
      as_aux_lemma =>
        have fromWindows {β : ℤ} (H : ∃ W : SignedCutWitness (F) (capShellMaps (B) G),p.val ∈ interior ((inclusion (B) true) ⁻¹' W.T) ∧ supportRestriction 4 W.cf z = (integerToRationalRelativeH W.Tᶜ 4).hom (β • twoCopyCutClass (capShellMaps (B) G) W.glue W.T W.avoid)) :
            ∃ W : SignedCutWitness (F) (capShellMaps (B) G),p.val ∈ interior ((inclusion (B) true) ⁻¹' W.T) ∧ physicalBoundaryCubeRead x d n hn p f W.T β z := by
          obtain ⟨W,h,hw⟩ := H
          exact ⟨W,h,originalOutwardPointFromSameCut x d n hn G W.T W.cf β p f bot h W.glue W.avoid z hw⟩
        apply fromWindows
        as_aux_lemma =>
          apply normalizePhysicalCutFromClocks (B) p f zero G bot (Gen (.inr p)) _ ε r he hr collar clock
            _ ac z pos _ (fun q => convertChartModel tangentNormalSplit4.symm
              (signedNativePointChart (Gen (.inr p)) (actualDoubleGeneratorCalibration x d n hn (.inr p) (Gen (.inr p) q)) (law.2.1 _ _)))
          · intro q hj ep
            exact signedAtGenuineOverlap x d n hn Gen law (.inr p) (i q) q hj
              ((hi q).symm ▸ (actualGC01Data x d n hn).atlas.mem_chart_source q) ep (ac q)
          · exact stars (inclusion (B) true p.val) ⟨p.val,rfl⟩
          · exact unit
#print axioms actualDouble_to_originalCap_outward
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
