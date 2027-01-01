import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleSmoothAtlas
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Change only the Euclidean coordinates, never the underlying manifold. -/
def linearPostChart {M E F : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃L[ℝ] F) (a : OpenPartialHomeomorph M E) :
    OpenPartialHomeomorph M F := a.trans L.toHomeomorph.toOpenPartialHomeomorph

theorem linearPostChart_transition {M E F : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃L[ℝ] F) (a b : OpenPartialHomeomorph M E)
    (h : ContDiffOn ℝ ∞ (fun u => b (a.symm u)) (a.target ∩ a.symm ⁻¹' b.source)) :
    ContDiffOn ℝ ∞
      (fun u => linearPostChart L b ((linearPostChart L a).symm u))
      ((linearPostChart L a).target ∩ (linearPostChart L a).symm ⁻¹'
        (linearPostChart L b).source) := by
  let S := (linearPostChart L a).target ∩ (linearPostChart L a).symm ⁻¹'
    (linearPostChart L b).source
  have hm : MapsTo L.symm S (a.target ∩ a.symm ⁻¹' b.source) := by
    intro u hu
    exact ⟨hu.1.2,hu.2.1⟩
  have hi : ContDiffOn ℝ ∞ L.symm S := L.symm.contDiff.contDiffOn
  have hc := h.comp hi hm
  have ho : ContDiffOn ℝ ∞ L Set.univ := L.contDiff.contDiffOn
  exact ho.comp hc (fun _ _ => Set.mem_univ _)

def linearTransportChartedSpace {M E F : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃L[ℝ] F) (C : ChartedSpace E M) : ChartedSpace F M where
  atlas := linearPostChart L '' C.atlas
  chartAt p := linearPostChart L (C.chartAt p)
  mem_chart_source p := ⟨C.mem_chart_source p,Set.mem_univ _⟩
  chart_mem_atlas p := ⟨C.chartAt p,C.chart_mem_atlas p,rfl⟩

/-- The transport proves smooth compatibility, rather than coercing two
non-definitionally equal Euclidean models. -/
theorem linearTransport_isManifold {M E F : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃L[ℝ] F) (C : ChartedSpace E M)
    (hC : letI := C; IsManifold (modelWithCornersSelf ℝ E) ∞ M) :
    letI := linearTransportChartedSpace L C
    IsManifold (modelWithCornersSelf ℝ F) ∞ M := by
  letI := C
  letI := hC
  letI := linearTransportChartedSpace L C
  refine { compatible := ?_ }
  intro a b ha hb
  obtain ⟨a,ha,rfl⟩ := ha
  obtain ⟨b,hb,rfl⟩ := hb
  have hab := hC.toHasGroupoid.compatible ha hb
  have hba := hC.toHasGroupoid.compatible hb ha
  have hforward : ContDiffOn ℝ ∞ (fun u => b (a.symm u))
      (a.target ∩ a.symm ⁻¹' b.source) := by
    change ContDiffOn ℝ ∞ (fun u => b (a.symm u))
      ((id : E → E) ⁻¹' (a.target ∩ a.symm ⁻¹' b.source) ∩ range (id : E → E)) ∧ _ at hab
    simpa only [preimage_id,range_id,inter_univ] using hab.1
  have hreverse : ContDiffOn ℝ ∞ (fun u => a (b.symm u))
      (b.target ∩ b.symm ⁻¹' a.source) := by
    change ContDiffOn ℝ ∞ (fun u => a (b.symm u))
      ((id : E → E) ⁻¹' (b.target ∩ b.symm ⁻¹' a.source) ∩ range (id : E → E)) ∧ _ at hba
    simpa only [preimage_id,range_id,inter_univ] using hba.1
  exact selfModel_pair_mem_groupoid _ _
    (linearPostChart_transition L a b hforward) (linearPostChart_transition L b a hreverse)

#print axioms linearPostChart_transition
#print axioms linearTransport_isManifold
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
