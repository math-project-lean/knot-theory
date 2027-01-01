import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OutgoingEndDomain
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingProduct
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartPosting
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalPunctured
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalMap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartCoordinates
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OriginalTubeInChart
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply NativeEndParameterGeometry
open GG13 GG14 GG17 GG21PositiveAxisPoint GG21OutgoingEndDomain GG21PositiveNormalWinding

open GG21FullChartDomain GG21FullChartPosting GG21EndNormalComparison
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

open GG21FullChartCoordinates
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (anchor : Circle)

def tubeSliceRadius : ℝ := Classical.choose (exists_original_slice_product_ball S anchor)
theorem tubeSliceRadius_pos : 0<tubeSliceRadius S anchor :=
  (Classical.choose_spec (exists_original_slice_product_ball S anchor)).1
theorem tubeSliceRadius_lt : tubeSliceRadius S anchor<KnotHolonomy.Family.KnotTubularNeighborhood.tubeRadius K :=
  (Classical.choose_spec (exists_original_slice_product_ball S anchor)).2.1

theorem originalSlice_bounds (v : Model 2) (hv : ‖v‖<tubeSliceRadius S anchor) :
    dist (splitCoordinates (originalNormalSliceCoordinates S anchor v)).1 (tangentBase S anchor)<chartRadius S anchor ∧
    ‖(splitCoordinates (originalNormalSliceCoordinates S anchor v)).2‖<chartRadius S anchor ∧
    originalEndTube (d:=d) true (positiveEndCoordinates anchor) v ∈
      (S.atlas.charts (positiveAxisSurface (d:=d) anchor)).chart.chart.target :=
  (Classical.choose_spec (exists_original_slice_product_ball S anchor)).2.2 v hv

variable (r : ℝ) (hr : 0<r) (hsmall : r<tubeSliceRadius S anchor)

def originalSliceProductValue (c : Circle) : NativeTangent × ℂ :=
  splitCoordinates (originalNormalSliceCoordinates S anchor (nativeCircleVector r c))

include hr hsmall in
theorem originalSliceProductValue_continuous : Continuous (originalSliceProductValue S anchor r) := by
  apply continuous_iff_continuousAt.mpr
  intro c
  have hb := originalSlice_bounds S anchor (nativeCircleVector r c)
    (by rw [nativeCircleVector_norm r hr c]; exact hsmall)
  have hv : Continuous (nativeCircleVector r) := by
    unfold nativeCircleVector
    exact (continuous_const : Continuous (fun _ : Circle => r)).smul (complexToNative.continuous.comp continuous_subtype_val)
  exact splitCoordinates_continuous.continuousAt.comp
    ((originalNormalSliceCoordinates_smoothAt_of_target S anchor _ hb.2.2).continuousAt.comp hv.continuousAt)

def originalTubeInProduct : C(Circle,ActualProduct S anchor) where
  toFun c :=
    let v := nativeCircleVector r c
    let b := originalSlice_bounds S anchor v (by rw [nativeCircleVector_norm r hr c]; exact hsmall)
    (⟨(originalSliceProductValue S anchor r c).1,b.1⟩,
     ⟨(originalSliceProductValue S anchor r c).2,b.2.1,by
       intro hz
       have hn : v≠0 := by
         intro hv
         have he := nativeCircleVector_norm r hr c
         change ‖v‖=r at he
         rw [hv,norm_zero] at he
         linarith
       have ht : (anchor,v) ∈ KnotHolonomy.Family.KnotTubularNeighborhood.tubeDomainOpen K := by
         change ‖v‖<KnotHolonomy.Family.KnotTubularNeighborhood.tubeRadius K
         rw [nativeCircleVector_norm r hr c]
         exact hsmall.trans (tubeSliceRadius_lt S anchor)
       apply originalNormalSliceCoordinates_nonzero S anchor v ht hn b.2.2
       have he := congrArg complexToNative hz
       change complexToNative (complexToNative.symm (normalProjection (originalNormalSliceCoordinates S anchor v))) = complexToNative 0 at he
       simpa only [complexToNative.apply_symm_apply,map_zero] using he⟩)
  continuous_toFun :=
    ((continuous_fst.comp (originalSliceProductValue_continuous S anchor r hr hsmall)).subtype_mk _).prodMk
      ((continuous_snd.comp (originalSliceProductValue_continuous S anchor r hr hsmall)).subtype_mk _)

theorem originalTubeInProduct_coordinates (c : Circle) :
    productCoordinates S anchor (originalTubeInProduct S anchor r hr hsmall c) =
      originalNormalSliceCoordinates S anchor (nativeCircleVector r c) :=
  fullCoordinates_split _

theorem originalTubeInProduct_physical_readback (c : Circle) :
    (physicalPosting S anchor (originalTubeInProduct S anchor r hr hsmall c)).val =
      originalEndTube (d:=d) true (positiveEndCoordinates anchor) (nativeCircleVector r c) := by
  change (S.atlas.charts (positiveAxisSurface (d:=d) anchor)).chart.chart
    (productCoordinates S anchor (originalTubeInProduct S anchor r hr hsmall c)) = _
  rw [originalTubeInProduct_coordinates]
  exact (S.atlas.charts (positiveAxisSurface (d:=d) anchor)).chart.chart.right_inv
    (originalSlice_bounds S anchor (nativeCircleVector r c)
      (by rw [nativeCircleVector_norm r hr c]; exact hsmall)).2.2
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OriginalTubeInChart
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OriginalTubeInChart.originalTubeInProduct
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OriginalTubeInChart.originalTubeInProduct_physical_readback
