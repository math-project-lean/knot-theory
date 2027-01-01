import DG10C993Output
noncomputable section
set_option autoImplicit false
open Set Function Metric
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open KnotHolonomy.Dots.SharedGeometry
open DG10975 DG10R980 DG10R991 DG10C993

/-- Fixed C0306-290. The family is selected once; the transverse modification
is selected for each requested ordered pair. This does not assert that the
pair-dependent modifications are one simultaneous global family. -/
structure DG10Data : Prop where
  finiteBumps : ∀ (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
    (f g:C(Sphere2,ActualCapInterior x d n hn)),ActualSeededSchedule x d n hn f g
  parameterDerivative : ∀ (m:ℕ) (z:E4) (b:Fin m→ℝ) (v:Fin m→E4),
    HasFDerivAt (bumpTranslation z b) (parameterLinear b) v
  physicalNormal : ∀ (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
    (f:C(Sphere2,ActualCapInterior x d n hn)) (q:Sphere2),ActualPointControl x d n hn f q
  actualPairs : ∀ (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (p:ℕ)
    (w:ℝ),0<w→w<capCollarWidth x d→OriginalFamilyOutput x d p

namespace DG10
/-- Original DG08/DG09 actual producers, with no additional geometric input. -/
theorem actual : DG10Data := by
  refine ⟨actual_labelled_window_schedule, ?_, actual_point_supported_parameter, original_family_output⟩
  intro m z b v
  exact bumpTranslation_parameter_derivative z b v

end DG10
end KnotHolonomy.ContractRevision20261117.SourceForward0306
