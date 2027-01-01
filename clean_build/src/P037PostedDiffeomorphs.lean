import P037SmoothGluing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Posted

variable {M X E EM EX HM HX ι : Type*}
  [TopologicalSpace M] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [TopologicalSpace HM] [TopologicalSpace HX]
  [ChartedSpace HM M] [ChartedSpace HX X]
  (I : ModelWithCorners ℝ EM HM) (J : ModelWithCorners ℝ EX HX)
  (L : M → X) (hL : IsOpenEmbedding L)
  (CM : ι → PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
  (CX : ι → PartialDiffeomorph J 𝓘(ℝ,E) X E ∞)
  (cover : ∀ a : M, ∃ i, a ∈ (CM i).source)
  (eqCharts : ∀ i, (CX i).toOpenPartialHomeomorph =
    (CM i).toOpenPartialHomeomorph.lift_openEmbedding hL)

include eqCharts in
theorem posted_mem (i : ι) (a : M) (ha : a ∈ (CM i).source) : L a ∈ (CX i).source := by
  change L a ∈ (CX i).toOpenPartialHomeomorph.source
  rw [eqCharts]
  exact ⟨a,ha,rfl⟩

include eqCharts in
theorem posted_chart (i : ι) (a : M) : CX i (L a) = CM i a := by
  change (CX i).toOpenPartialHomeomorph (L a) = _
  rw [eqCharts,OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

include cover eqCharts in
theorem posting_smooth : ContMDiff I J ∞ L := by
  intro a
  obtain ⟨i,hi⟩ := cover a
  have hx : CM i a ∈ (CX i).target := by
    rw [←posted_chart I J L hL CM CX eqCharts i a]
    exact (CX i).map_source (posted_mem I J L hL CM CX eqCharts i a hi)
  have hc := ((CX i).contMDiffOn_invFun.contMDiffAt ((CX i).open_target.mem_nhds hx)).comp a
    ((CM i).contMDiffOn_toFun.contMDiffAt ((CM i).open_source.mem_nhds hi))
  apply hc.congr_of_eventuallyEq
  filter_upwards [(CM i).open_source.mem_nhds hi] with b hb
  change L b = (CX i).symm (CM i b)
  rw [←posted_chart I J L hL CM CX eqCharts i b]
  exact ((CX i).left_inv (posted_mem I J L hL CM CX eqCharts i b hb)).symm

include cover eqCharts in
theorem posting_inverse_smooth (hM : Nonempty M) :
    letI := hM
    ContMDiffOn J I ∞ (hL.toOpenPartialHomeomorph L).symm
      (hL.toOpenPartialHomeomorph L).target := by
  letI := hM
  let e := hL.toOpenPartialHomeomorph L
  intro p hp
  have hp' : p ∈ range L := by
    simpa only [e,IsOpenEmbedding.toOpenPartialHomeomorph_target] using hp
  obtain ⟨a,rfl⟩ := hp'
  obtain ⟨i,hi⟩ := cover a
  have hxi := posted_mem I J L hL CM CX eqCharts i a hi
  have hcm : CX i (L a) ∈ (CM i).target := by
    rw [posted_chart I J L hL CM CX eqCharts i a]
    exact (CM i).map_source hi
  have hc := ((CM i).contMDiffOn_invFun.contMDiffAt ((CM i).open_target.mem_nhds hcm)).comp (L a)
    ((CX i).contMDiffOn_toFun.contMDiffAt ((CX i).open_source.mem_nhds hxi))
  apply (hc.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(CX i).open_source.mem_nhds hxi] with z hz
  have hz' : z ∈ L '' (CM i).source := by
    change z ∈ (CX i).toOpenPartialHomeomorph.source at hz
    rwa [eqCharts] at hz
  obtain ⟨b,hb,rfl⟩ := hz'
  change e.symm (L b) = (CM i).symm (CX i (L b))
  rw [posted_chart I J L hL CM CX eqCharts i b]
  exact (e.left_inv (by change b ∈ (univ : Set M);trivial)).trans
    ((CM i).left_inv hb).symm

/-- The actual open posting and its actual inverse are a partial diffeomorphism. -/
def postingDiffeomorph (hM : Nonempty M) : PartialDiffeomorph I J M X ∞ := by
  letI := hM
  let e := hL.toOpenPartialHomeomorph L
  exact {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := (posting_smooth I J L hL CM CX cover eqCharts).contMDiffOn
    contMDiffOn_invFun := posting_inverse_smooth I J L hL CM CX cover eqCharts hM }

theorem postingDiffeomorph_value (hM : Nonempty M) (a : M) :
    postingDiffeomorph I J L hL CM CX cover eqCharts hM a = L a := rfl

theorem postingDiffeomorph_source (hM : Nonempty M) :
    (postingDiffeomorph I J L hL CM CX cover eqCharts hM).source = univ := rfl

theorem postingDiffeomorph_target (hM : Nonempty M) :
    (postingDiffeomorph I J L hL CM CX cover eqCharts hM).target = range L := by
  letI := hM
  change (hL.toOpenPartialHomeomorph L).target = range L
  simp only [IsOpenEmbedding.toOpenPartialHomeomorph_target]

theorem smoothAt_of_posting (e : PartialDiffeomorph I J M X ∞) (he : e.source = univ)
    (f : X → X) (g : M → M) (hg : ContMDiff I I ∞ g)
    (law : ∀ a, f (e a) = e (g a)) (a : M) : ContMDiffAt J J ∞ f (e a) := by
  have ha : a ∈ e.source := he ▸ mem_univ a
  have ht := e.map_source ha
  have hgi : g (e.symm (e a)) ∈ e.source := he ▸ mem_univ _
  have hc := (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hgi)).comp (e a)
    ((hg (e.symm (e a))).comp (e a)
      (e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds ht)))
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds ht] with z hz
  change f z = e (g (e.symm z))
  exact (congrArg f (e.right_inv hz)).symm.trans (law (e.symm z))

#print axioms postingDiffeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Posted
