import P015OutgoingBoundaryMetricPullback
import P015OutgoingOriginalEndMetric

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceSmoothTensorPullback
open SourceCapPuncturedSpherePhysical SourceCapCommonCollarExtension SourceCapAmbientSphereMetric
open SourceActualCapSphereCoordinates SourceActualCapSphereCollar SourceCapMetricBoundaryCoverage
open SourceCapMatchedCollarMetric
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ContractRevision20261020 NativeProductEndSmoothOneForm NativeProductEndCoordinateChart
open GG41OutgoingRegularMetric
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

def outgoingRegularBoundaryToSphere (y : outgoingRegularBoundaryOpen x d n) :
    capPuncturedSphereOpen x d n :=
  ⟨y.val.val.1, outgoingRegularBoundary_has_cover x d n y,
    capSphereCollar_sphere_subset_target x d (by
      have he : (capBranchedProjection x d n y.val.val.1).val = y.val.val.2.val := y.val.property
      rw [he]; exact y.val.val.2.property)⟩

theorem outgoingRegularBoundarySphere_coordinates (y : outgoingRegularBoundaryOpen x d n) :
    capPuncturedSphereCoordinates x d n (outgoingRegularBoundaryToSphere x d n y) =
      (y.val.val.2,0) := by
  let a := outgoingRegularBoundaryToSphere x d n y
  let q := capPuncturedSphereCoordinates x d n a
  have hp : capSphereCollar x d q = y.val.val.2.val :=
    (capPuncturedSphereCoordinates_projection x d n a).trans y.val.property
  have ht : q.2=0 := (capSphereCollar_boundary_readback x d q
    (capPuncturedSphereCoordinates_source x d n a)).mp (by rw [hp]; exact y.val.val.2.property)
  have hb : q.1 = y.val.val.2 := by
    apply Subtype.ext
    calc
      q.1.val = capSphereCollar x d (q.1,0) := by
        rw [capSphereCollar_apply]
        exact ((actualCapSphereFlowData x d).zero q.1.val).symm
      _ = capSphereCollar x d q := by rw [← ht]
      _ = y.val.val.2.val := hp
  exact Prod.ext hb ht

def outgoingRegularBoundarySphere (y : outgoingRegularBoundaryOpen x d n) : Complement d.representative :=
  ⟨y.val.val.2,y.property⟩

def outgoingRegularBoundaryEnd (y : outgoingRegularBoundaryOpen x d n) :
    Complement d.representative × Completion.PositiveTime :=
  (outgoingRegularBoundarySphere x d n y,⟨2,by change (0:ℝ)<2; norm_num⟩)

theorem outgoingRegularBoundaryEnd_value_anchor (anchor : Circle) (y : outgoingRegularBoundaryOpen x d n) :
    capExtendedSphereProduct x d n hn anchor y.val.val.1 = outgoingRegularBoundaryEnd x d n y := by
  rw [show y.val.val.1 = (outgoingRegularBoundaryToSphere x d n y).val from rfl,
    capExtendedSphereProduct_value]
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst (outgoingRegularBoundarySphere_coordinates x d n y)
  · apply Subtype.ext
    change 2+(capPuncturedSphereCoordinates x d n _).2 = 2
    rw [outgoingRegularBoundarySphere_coordinates]
    simp

theorem outgoingRegularBoundarySphere_smooth :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff (modelWithCornersSelf ℝ (Fin 3 → ℝ)) (𝓡 3) ∞ (outgoingRegularBoundarySphere x d n) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact (ContMDiff.subtypeVal_comp_iff (complementOpen d.representative) _).mp
    (outgoingRegularBoundaryPhysical_smooth x d n hn)

theorem outgoingRegularBoundaryEnd_smooth :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff (modelWithCornersSelf ℝ (Fin 3 → ℝ)) Completion.ambientEndModel ∞
      (outgoingRegularBoundaryEnd x d n) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact (outgoingRegularBoundarySphere_smooth x d n hn).prodMk contMDiff_const

#print axioms outgoingRegularBoundarySphere_coordinates
#print axioms outgoingRegularBoundaryEnd_value_anchor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
