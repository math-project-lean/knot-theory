import GG39bFiniteSquarePartition
import GG39bFiniteChartEstimates

/-! Zero extension of the genuine compact native scalar into its fixed chart.
The support certificate keeps the extension away from the chart boundary and
therefore proves global C-infinity regularity and compact support in coordinates. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1000000
open Set Function Topology Filter
open scoped ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bNativeClosure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

def coordinate (e : OpenPartialHomeomorph M F) (f : M → ℝ) (z : F) : ℝ := by
  classical
  exact if z ∈ e.target then f (e.symm z) else 0

theorem coordinate_at_chart (e : OpenPartialHomeomorph M F) (f : M → ℝ)
    (x : M) (hx : x ∈ e.source) : coordinate e f (e x) = f x := by
  simp [coordinate, e.map_source hx, e.left_inv hx]

theorem coordinate_support (e : OpenPartialHomeomorph M F) (f : M → ℝ)
    (hsub : tsupport f ⊆ e.source) : support (coordinate e f) ⊆ e '' tsupport f := by
  intro z hz
  change coordinate e f z ≠ 0 at hz
  have ht : z ∈ e.target := by
    by_contra h
    exact hz (by simp [coordinate,h])
  have hn : f (e.symm z) ≠ 0 := by
    simpa only [coordinate, if_pos ht] using hz
  exact ⟨e.symm z, subset_closure hn, e.right_inv ht⟩

theorem coordinate_tsupport (e : OpenPartialHomeomorph M F) (f : M → ℝ)
    (hc : HasCompactSupport f) (hsub : tsupport f ⊆ e.source) :
    tsupport (coordinate e f) ⊆ e '' tsupport f := by
  exact closure_minimal (coordinate_support e f hsub)
    (hc.image_of_continuousOn (e.continuousOn.mono hsub)).isClosed

theorem coordinate_compact (e : OpenPartialHomeomorph M F) (f : M → ℝ)
    (hc : HasCompactSupport f) (hsub : tsupport f ⊆ e.source) :
    HasCompactSupport (coordinate e f) :=
  (hc.image_of_continuousOn (e.continuousOn.mono hsub)).of_isClosed_subset
    isClosed_closure (coordinate_tsupport e f hc hsub)

theorem coordinate_smooth (e : OpenPartialHomeomorph M F) (f : M → ℝ)
    (hc : HasCompactSupport f) (hsub : tsupport f ⊆ e.source)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hei : ContMDiffOn 𝓘(ℝ,F) I ∞ e.symm e.target) :
    ContDiff ℝ ∞ (coordinate e f) := by
  apply contMDiff_iff_contDiff.mp
  apply contMDiff_of_tsupport
  intro z hz
  obtain ⟨x,hx,hxz⟩ := coordinate_tsupport e f hc hsub hz
  have ht : z ∈ e.target := hxz ▸ e.map_source (hsub hx)
  have hcomp : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ) ∞ (f ∘ e.symm) z :=
    (hf (e.symm z)).comp z (hei.contMDiffAt (e.open_target.mem_nhds ht))
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds ht] with y hy
  simp [coordinate,hy]

#print axioms coordinate_smooth
#print axioms coordinate_compact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bNativeClosure
