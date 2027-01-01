import DG11R1013SignedTarget
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1013
open PD04 PD05 GC01 GC02 DG01.RationalCap
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open PD06
variable (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
local notation "Y" => ActualAuxiliaryDouble x d n hn
/-- The SAME original cofinal-positive PN atlas supplies its signed linear
relative action. This does not identify it with an arbitrary extChartAt Q. -/
theorem actual_cap_signed_target_supplier :
 letI:=actualBoundaryChartedSpace x d n hn
 letI:=censusCapT2 (actualGC01Data x d n hn)
 ∃Gen:ActualDoubleGenerator x d n hn→OpenPartialHomeomorph Y DoubleCoordinates,
 ∃law:ProducedGeneratorOrientationLaws x d n hn Gen (actualGC01Data x d n hn).atlas,
 ∃i:Y→ActualDoubleGenerator x d n hn,
 let a:=fun q:Y=>convertChartModel tangentNormalSplit4.symm
   (signedNativePointChart (Gen (i q))
    (actualDoubleGeneratorCalibration x d n hn (i q) (Gen (i q) q)) (law.2.1 _ _))
 ∃ac:∀q,q∈(a q).source,∃v:AbsoluteH Y 4,
 positiveReadback 4 (trueFourPointOrientation a ac) ((absoluteToUnivSupport Y 4).hom.hom v) ∧
 CofinalSignedHulls 4 (Set.univ:Set Y) (trueFourPointOrientation a ac) ∧
 ∀q:Y,
 let s:=actualDoubleGeneratorCalibration x d n hn (i q) (Gen (i q) q)
 let hs:s^2=1:=law.2.1 _ _
 q∈(signedNativePointChart (Gen (i q)) s hs).source ∧
 0<LinearMap.det (actualPointOrientationCorrectionIso s hs).toLinearMap*s ∧
 integralRelativeHomologyMap 4
   (actualPointOrientationCorrectionIso s hs:C(RawDoubleCoords,RawDoubleCoords))
   (signedTarget_puncture s hs)=(SignType.sign s:ℤ) • LinearMap.id := by
 letI:=actualBoundaryChartedSpace x d n hn
 letI:=censusCapT2 (actualGC01Data x d n hn)
 obtain ⟨Gen,law,i,ac,v,pos,_,_,co,_⟩:=PD06.actual.{0}.capAndClosedDouble x d n hn
 refine ⟨Gen,law,i,ac,v,pos,co,?_⟩
 intro q
 exact ⟨(ac q).1,signedTarget_positive _ _,signedTarget_relative_action _ _⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1013
