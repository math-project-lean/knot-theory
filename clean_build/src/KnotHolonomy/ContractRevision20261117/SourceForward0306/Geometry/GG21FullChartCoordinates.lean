import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OutgoingEndDomain
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingProduct
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartPosting
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalPunctured
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalMap
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartCoordinates
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply NativeEndParameterGeometry
open GG13 GG14 GG17 GG21PositiveAxisPoint GG21OutgoingEndDomain GG21PositiveNormalWinding

open GG21FullChartDomain GG21FullChartPosting GG21EndNormalComparison
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

def nativeTangentPart (y : Model 4) : NativeTangent := ⟨tangentialProjection y,by
  ext i
  fin_cases i <;> simp [normalProjection,tangentialProjection,EuclideanSpace.inner_single_left,
    EuclideanSpace.basisFun_apply]⟩

def splitCoordinates (y : Model 4) : NativeTangent × ℂ :=
  (nativeTangentPart y,complexToNative.symm (normalProjection y))

theorem splitCoordinates_continuous : Continuous splitCoordinates :=
  (tangentialProjection.continuous.subtype_mk _).prodMk
    (complexToNative.symm.continuous.comp normalProjection.continuous)

theorem fullCoordinates_split (y : Model 4) : fullCoordinates (splitCoordinates y)=y := by
  change tangentialProjection y+normalInclusion (complexToNative (complexToNative.symm (normalProjection y)))=y
  rw [complexToNative.apply_symm_apply,original_native_decomposition]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (anchor : Circle)

theorem splitCoordinates_axis : splitCoordinates (positiveAxisPoint S anchor)=(tangentBase S anchor,0) := by
  apply Prod.ext
  · apply Subtype.ext
    have h := original_native_decomposition (positiveAxisPoint S anchor)
    rw [positiveAxisPoint_normal_zero,map_zero,add_zero] at h
    exact h
  · change complexToNative.symm (normalProjection (positiveAxisPoint S anchor))=0
    rw [positiveAxisPoint_normal_zero,map_zero]

/-- The actual old tube slice lands in the produced full-chart product ball
on an internally constructed normal ball, also inside the SAME old knot tube. -/
theorem exists_original_slice_product_ball : ∃ r : ℝ, 0<r ∧
    r < KnotHolonomy.Family.KnotTubularNeighborhood.tubeRadius K ∧
    ∀v : Model 2, ‖v‖<r →
      dist (splitCoordinates (originalNormalSliceCoordinates S anchor v)).1 (tangentBase S anchor)<chartRadius S anchor ∧
      ‖(splitCoordinates (originalNormalSliceCoordinates S anchor v)).2‖<chartRadius S anchor ∧
      originalEndTube (d:=d) true (positiveEndCoordinates anchor) v ∈
        (S.atlas.charts (positiveAxisSurface (d:=d) anchor)).chart.chart.target := by
  have hc := splitCoordinates_continuous.continuousAt.comp
    (originalNormalSliceCoordinates_smoothAt S anchor).continuousAt
  have hzero : splitCoordinates (originalNormalSliceCoordinates S anchor 0)=(tangentBase S anchor,0) := by
    rw [originalNormalSliceCoordinates_zero,splitCoordinates_axis]
  have hn : {v : Model 2 | splitCoordinates (originalNormalSliceCoordinates S anchor v) ∈
      Metric.ball (tangentBase S anchor,0) (chartRadius S anchor)} ∈ 𝓝 0 := by
    apply hc.preimage_mem_nhds
    simp only [Function.comp_apply,hzero]
    exact Metric.ball_mem_nhds _ (chartRadius_pos S anchor)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hn (originalPositiveEndTube_eventually_target S anchor))
  let r := min δ (KnotHolonomy.Family.KnotTubularNeighborhood.tubeRadius K / 2)
  have hK := KnotHolonomy.Family.KnotTubularNeighborhood.tubeRadius_pos K
  refine ⟨r,lt_min hδ (half_pos hK),?_,?_⟩
  · exact (min_le_right _ _).trans_lt (half_lt_self hK)
  · intro v hv
    have h := hsub (show v∈Metric.ball (0:Model 2) δ by
      simpa only [Metric.mem_ball,dist_zero_right] using hv.trans_le (min_le_left _ _))
    have hpair : dist (splitCoordinates (originalNormalSliceCoordinates S anchor v)).1 (tangentBase S anchor)<chartRadius S anchor ∧
        ‖(splitCoordinates (originalNormalSliceCoordinates S anchor v)).2‖<chartRadius S anchor := by
      simpa only [Set.mem_setOf_eq,Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right] using h.1
    exact ⟨hpair.1,hpair.2,h.2⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartCoordinates
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartCoordinates.fullCoordinates_split
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartCoordinates.exists_original_slice_product_ball
