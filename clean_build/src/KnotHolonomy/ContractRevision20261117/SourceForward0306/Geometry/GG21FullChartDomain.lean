import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OutgoingEndDomain
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingProduct
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartDomain
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply NativeEndParameterGeometry
open GG13 GG14 GG17 GG21PositiveAxisPoint GG21OutgoingEndDomain GG21PositiveNormalWinding

abbrev NativeTangent := normalProjection.ker

def fullCoordinates (q : NativeTangent × ℂ) : Model 4 :=
  q.1.val + normalInclusion (complexToNative q.2)

theorem fullCoordinates_continuous : Continuous fullCoordinates :=
  (continuous_subtype_val.comp continuous_fst).add
    (normalInclusion.continuous.comp (complexToNative.continuous.comp continuous_snd))

theorem fullCoordinates_normal (q : NativeTangent × ℂ) :
    normalProjection (fullCoordinates q) = complexToNative q.2 := by
  simp only [fullCoordinates,map_add,original_normalProjection_inclusion]
  have h : normalProjection q.1.val=0 := q.1.property
  rw [h,zero_add]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (anchor : Circle)

def tangentBase : NativeTangent := ⟨positiveAxisPoint S anchor,positiveAxisPoint_normal_zero S anchor⟩

theorem exists_full_chart_product_radius : ∃ R : ℝ, 0<R ∧
    ∀ q : NativeTangent × ℂ, dist q.1 (tangentBase S anchor)<R → ‖q.2‖<R →
      fullCoordinates q ∈ (S.atlas.charts (positiveAxisSurface (d:=d) anchor)).chart.chart.source ∧
      (S.atlas.charts (positiveAxisSurface (d:=d) anchor)).chart.chart (fullCoordinates q) ∈
        actualEndOpen S.completion true := by
  let C := S.atlas.charts (positiveAxisSurface (d:=d) anchor)
  let z := positiveAxisPoint S anchor
  let b := (tangentBase S anchor,(0:ℂ))
  have hb : fullCoordinates b=z := by simp [fullCoordinates,b,tangentBase,z]
  have hz : z∈C.chart.chart.source := positiveAxisPoint_source S anchor
  have hc : ContinuousAt (fun q : NativeTangent × ℂ => C.chart.chart (fullCoordinates q)) b := by
    have h := C.chart.chart.continuousOn.continuousAt (C.chart.chart.open_source.mem_nhds hz)
    rw [←hb] at h
    exact h.comp fullCoordinates_continuous.continuousAt
  have he : C.chart.chart z∈actualEndOpen S.completion true := by
    have h := positiveAxisPoint_outgoing S anchor
    change C.chart.chart (normalUniformizingCoordinates nu z)∈_ at h
    rw [positiveAxisPoint_uniformizing_fixed S anchor nu] at h
    exact h
  have hs : {q : NativeTangent × ℂ | fullCoordinates q∈C.chart.chart.source} ∈ 𝓝 b := by
    apply fullCoordinates_continuous.continuousAt.preimage_mem_nhds
    rw [hb]
    exact C.chart.chart.open_source.mem_nhds hz
  have hn : {q : NativeTangent × ℂ | C.chart.chart (fullCoordinates q)∈actualEndOpen S.completion true} ∈ 𝓝 b := by
    apply hc.preimage_mem_nhds
    rw [hb]
    exact (actualEndOpen S.completion true).isOpen.mem_nhds he
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hn)
  refine ⟨R,hR,fun q hq hn=>hsub ?_⟩
  change dist q b<R
  simpa only [Prod.dist_eq,max_lt_iff,dist_zero_right,b] using And.intro hq hn
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartDomain
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartDomain.fullCoordinates_normal
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartDomain.exists_full_chart_product_radius
