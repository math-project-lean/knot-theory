import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleStandardModel
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- After the fixed standard-coordinate transport, an original interior
copy chart reads the EXACT original ordered four-coordinate chart. There is
no permutation sign left over from the intermediate tangential-normal split. -/
theorem originalInterior_standard_coordinates (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (side : Bool) (p b : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    b ∈ (chartAt (EuclideanHalfSpace 4) p).source ∩ (actualBoundary x d n hn)ᶜ →
    linearPostChart tangentNormalSplit4.symm (actualDoubleInteriorChart x d n hn side p)
      (inclusion (actualBoundary x d n hn) side b) =
        extChartAt (modelWithCornersEuclideanHalfSpace 4) p b := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  intro hb
  change tangentNormalSplit4.symm
    (actualDoubleInteriorChart x d n hn side p (inclusion (actualBoundary x d n hn) side b)) = _
  rw [actualDoubleInteriorChart_forward x d n hn side p b hb]
  exact tangentNormalSplit4.symm_apply_apply _

/-- Exact source matching of the standard-coordinate first-copy chart. -/
theorem originalInterior_standard_source (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (side : Bool) (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    (linearPostChart tangentNormalSplit4.symm
      (actualDoubleInteriorChart x d n hn side p)).source =
      inclusion (actualBoundary x d n hn) side ''
        ((chartAt (EuclideanHalfSpace 4) p).source ∩ (actualBoundary x d n hn)ᶜ) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  change (actualDoubleInteriorChart x d n hn side p).source ∩ Set.univ = _
  rw [Set.inter_univ,actualDoubleInteriorChart_source]

/-- Literal reflection exchanges the two standard-coordinate interior
charts without changing their coordinate values. Opposite orientation on
the second copy is a separate orientation datum, not a change in this map. -/
theorem originalInterior_reflection_standard_coordinates (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (side : Bool) (p b : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    b ∈ (chartAt (EuclideanHalfSpace 4) p).source ∩ (actualBoundary x d n hn)ᶜ →
    linearPostChart tangentNormalSplit4.symm (actualDoubleInteriorChart x d n hn (!side) p)
      (reflection (actualBoundary x d n hn) (inclusion (actualBoundary x d n hn) side b)) =
    linearPostChart tangentNormalSplit4.symm (actualDoubleInteriorChart x d n hn side p)
      (inclusion (actualBoundary x d n hn) side b) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  intro hb
  rw [reflection_inclusion]
  rw [originalInterior_standard_coordinates x d n hn (!side) p b hb,
    originalInterior_standard_coordinates x d n hn side p b hb]

#print axioms originalInterior_standard_coordinates
#print axioms originalInterior_standard_source
#print axioms originalInterior_reflection_standard_coordinates
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
