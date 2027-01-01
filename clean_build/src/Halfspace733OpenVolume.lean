import ExactR013Attachment731RegularMeasure
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry

theorem halfspace733_open_image_volume_pos
    (O : Set (EuclideanHalfSpace 4)) (ho : IsOpen O) (hne : O.Nonempty) :
    0 < volume ((𝓡∂ 4) '' O) := by
  obtain ⟨V,hV,eq⟩ := (isOpen_induced_iff.mp ho)
  obtain ⟨a,ha⟩ := hne
  have hav : (𝓡∂ 4) a ∈ V := by
    change a ∈ (Subtype.val : EuclideanHalfSpace 4 → E4) ⁻¹' V
    rwa [eq]
  have hc := (𝓡∂ 4).range_subset_closure_interior (mem_range_self a)
  have hn : (V ∩ interior (range (𝓡∂ 4))).Nonempty :=
    (mem_closure_iff_nhds.mp hc) V (hV.mem_nhds hav)
  have hp : 0 < volume (V ∩ interior (range (𝓡∂ 4))) :=
    (hV.inter isOpen_interior).measure_pos volume hn
  apply hp.trans_le (measure_mono _)
  rintro z ⟨hz,hi⟩
  obtain ⟨b,rfl⟩ := interior_subset hi
  refine ⟨b,?_,rfl⟩
  rw [← eq]
  exact hz
#print axioms halfspace733_open_image_volume_pos
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
