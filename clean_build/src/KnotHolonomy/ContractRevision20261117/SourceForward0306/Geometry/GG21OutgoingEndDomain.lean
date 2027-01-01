import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveAxisPoint
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OutgoingEndDomain
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open GG13 GG13StrictEndLocation GG14 GG17 GG21PositiveAxisPoint
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem positiveAxisPoint_outgoing (anchor : Circle) :
    uniformizingMap S.completion nu
      (S.atlas.charts (positiveAxisSurface (d:=d) anchor)).chart
      (positiveAxisPoint S anchor) ∈ actualEndOpen S.completion true := by
  rw [positiveAxisPoint_uniformizing_readback]
  change ∃ q, openEndMap true q = Completion.surfaceMap d (positiveAxisSurface (d:=d) anchor)
  simp only [positiveAxisSurface,Completion.surfaceMap_outerEnd]
  exact ⟨(K anchor,⟨2,by change (0:ℝ)<2; norm_num⟩),rfl⟩

/-- SAME actual axis point at original outer time two has an internally
produced whole native box in one original physical end and the strict tail.
Neither the end-domain inclusion nor its radius is a new source input. -/
theorem exists_positive_axis_outgoing_box (anchor : Circle) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀x∈fixedNativeBox (positiveAxisPoint S anchor) δ,
        x ∈ actualStrictTail S (positiveAxisSurface (d:=d) anchor) ∧
        uniformizingMap S.completion nu
          (S.atlas.charts (positiveAxisSurface (d:=d) anchor)).chart x ∈ actualEndOpen S.completion true := by
  let p := positiveAxisSurface (d:=d) anchor
  let z := positiveAxisPoint S anchor
  let C := S.atlas.charts p
  have hz : z ∈ actualStrictTail S p := positiveAxisPoint_strictTail S anchor
  have hside := positiveAxisPoint_outgoing S anchor
  have hc : ContinuousAt C.chart.chart (normalUniformizingCoordinates nu z) :=
    C.chart.chart.continuousOn.continuousAt (C.chart.chart.open_source.mem_nhds hz.1)
  have hm : ContinuousAt (uniformizingMap S.completion nu C.chart) z := by
    change ContinuousAt (C.chart.chart ∘ normalUniformizingCoordinates nu) z
    exact hc.comp (normalUniformizingCoordinates_continuous nu).continuousAt
  have he : {x | uniformizingMap S.completion nu C.chart x ∈ actualEndOpen S.completion true} ∈ 𝓝 z :=
    hm.preimage_mem_nhds ((actualEndOpen S.completion true).isOpen.mem_nhds hside)
  have hn := inter_mem ((actualStrictTail_open S p).mem_nhds hz) he
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨δ,hδ,hbox⟩ := exists_fixedNativeBox_subset z (Metric.ball z ε) Metric.isOpen_ball (Metric.mem_ball_self hε)
  exact ⟨δ,hδ,fun x hx=>hsub (hbox hx)⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OutgoingEndDomain
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OutgoingEndDomain.exists_positive_axis_outgoing_box

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OutgoingEndDomain.positiveAxisPoint_outgoing
