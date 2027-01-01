import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FieldNormalization
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel


def actualInwardPreSectionSpeed (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) : ℝ := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  exact actualScalarDerivativeOnVector x d n hn (actualBoundaryDefiningCandidate x d n hn) p
    (actualInwardPreSection x d n hn p)

theorem actualInwardPreSectionSpeed_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ) ∞
      (actualInwardPreSectionSpeed x d n hn) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  have hx := (actualInwardPreSection x d n hn).contMDiff
  have hr := (actualBoundaryDefiningCandidate_smooth x d n hn).contMDiff_tangentMap (m := ∞) (by simp)
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ (modelWithCornersSelf ℝ ℝ)).comp (hr.comp hx)

def actualPositiveSpeedRegion (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) : Set (CapFilledCarrier x d n) :=
  {p | 0 < actualInwardPreSectionSpeed x d n hn p}

theorem actualPositiveSpeedRegion_open (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    IsOpen (actualPositiveSpeedRegion x d n hn) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  exact isOpen_lt continuous_const (actualInwardPreSectionSpeed_smooth x d n hn).continuous

def actualNormalizedInwardVector (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    (p : CapFilledCarrier x d n) → TangentSpace (modelWithCornersEuclideanHalfSpace 4) p := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  exact fun p => (actualInwardPreSectionSpeed x d n hn p)⁻¹ • actualInwardPreSection x d n hn p

theorem actualNormalizedInwardVector_unit_speed (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualPositiveSpeedRegion x d n hn) :
    actualScalarDerivativeOnVector x d n hn (actualBoundaryDefiningCandidate x d n hn) p
      (actualNormalizedInwardVector x d n hn p) = 1 := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  change 0 < actualInwardPreSectionSpeed x d n hn p at hp
  unfold actualNormalizedInwardVector actualScalarDerivativeOnVector
  rw [map_smul, map_smul]
  change (actualInwardPreSectionSpeed x d n hn p)⁻¹ * actualInwardPreSectionSpeed x d n hn p = 1
  exact inv_mul_cancel₀ (ne_of_gt hp)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualInwardPreSectionSpeed_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualNormalizedInwardVector_unit_speed
