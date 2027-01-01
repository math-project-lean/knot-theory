import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ReadGlobalCapOnSignedCube
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06SignedStarInsideOriginalCube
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
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local notation "B" => actualBoundary x d n hn
local notation "Y" => ActualAuxiliaryDouble x d n hn
local notation "F" => range (inclusion (B) true)
theorem signedAtGenuineOverlap [T2Space (Y)]
    (Gen : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (Y) DoubleCoordinates)
    (law : ProducedGeneratorOrientationLaws x d n hn Gen (actualGC01Data x d n hn).atlas)
    (j k : ActualDoubleGenerator x d n hn) (q : (Y)) (hj : q ∈ (Gen j).source) (hk : q ∈ (Gen k).source) :
    let e := convertChartModel tangentNormalSplit4.symm (signedNativePointChart (Gen j)
        (actualDoubleGeneratorCalibration x d n hn j (Gen j q)) (law.2.1 _ _))
    let f := convertChartModel tangentNormalSplit4.symm (signedNativePointChart (Gen k)
        (actualDoubleGeneratorCalibration x d n hn k (Gen k q)) (law.2.1 _ _))
    ∀ (ep : q ∈ e.source) (fp : q ∈ f.source),physicalChartToZero 4 e q ep = physicalChartToZero 4 f q fp := by
  intro e f ep fp
  have h := signedSameGeneratorClocks x d n hn Gen _ law j k q hj hk
  exact pointRead_eq_of_positive4 e f q ep fp h.1 h.2
#print axioms signedAtGenuineOverlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
