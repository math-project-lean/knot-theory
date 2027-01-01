import P015FiniteNativeAtlasBridge
import P015OutgoingFixedParameterRegularity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open GG41Product GG41ProductMeasure

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- The actual sphere readout of the unchanged finite native boundary inverse
is smooth at every regular point of its exact original target. -/
theorem outgoingFixedBoundarySphere_smoothAt (i : OutgoingChartIndex x d n hn)
    (u : BoundaryCoord) (hu : u∈(outgoingFixedBoundaryChart x d n hn i).target)
    (hr : outgoingBoundaryParameter x d n hn i u∈range (capCoverInclusion x d n)) :
    ContMDiffAt (modelWithCornersSelf ℝ BoundaryCoord) (𝓡 3) ∞
      (fun v : BoundaryCoord => ((outgoingFixedBoundaryChart x d n hn i).symm v).val.2) u := by
  letI := outgoingBoundaryChartedSpace x d n hn
  let e := outgoingFixedBoundaryChart x d n hn i
  let U : TopologicalSpace.Opens BoundaryCoord :=
    ⟨e.target ∩ e.symm ⁻¹' (outgoingRegularBoundaryOpen x d n),
      e.symm.isOpen_inter_preimage (outgoingRegularBoundaryOpen x d n).isOpen⟩
  have huR : e.symm u∈outgoingRegularBoundaryOpen x d n := by
    apply (outgoingBoundary_cap_regular_iff x d n (e.symm u)).mp
    change ((outgoingFixedBoundaryChart x d n hn i).symm u).val.1∈_
    rw [congrFun (outgoingFixedBoundary_cap_parameter x d n hn i) u]
    exact hr
  have huU : u∈U := ⟨hu,huR⟩
  let f : U → outgoingRegularBoundaryOpen x d n := fun v => ⟨e.symm v.val,v.property.2⟩
  have hf : ContMDiff (modelWithCornersSelf ℝ BoundaryCoord)
      (modelWithCornersSelf ℝ BoundaryCoord) ∞ f := by
    apply (ContMDiff.subtypeVal_comp_iff (outgoingRegularBoundaryOpen x d n) f).mp
    intro v
    exact (outgoingFixedBoundaryChart_native_inverse_smoothAt x d n hn i v.val
      v.property.1).comp v (contMDiff_subtype_val (U := U)).contMDiffAt
  have hs := (outgoingRegularBoundaryPhysical_smooth x d n hn).comp hf
  exact (contMDiffAt_subtype_iff (x := (⟨u,huU⟩ : U))).mp (hs ⟨u,huU⟩)

#print axioms outgoingFixedBoundarySphere_smoothAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
