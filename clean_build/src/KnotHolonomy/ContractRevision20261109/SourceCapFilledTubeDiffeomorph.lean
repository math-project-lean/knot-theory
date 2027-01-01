import KnotHolonomy.ContractRevision20261109.SourceCapFilledSmoothManifold
import KnotHolonomy.ContractRevision20261109.SourceCapNativeTubeVolume

/-!
The SAME full native chart is a genuine diffeomorphism onto its original
open subset of the SAME filled smooth cap. This exposes actual tangent
transport through the branch axis without differentiating q_n at zero.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapFilledTubeDiffeomorph
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapLocalNativeTube SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph
open SourceCapFullModelDiffeomorph SourceCapSmoothChartReadback
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledChartEmbedding
open SourceCapFilledChartedSpace SourceCapAxisCoverCompatibility SourceCapFilledSmoothManifold

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem capFilledAxisChart_maximal (p : CapSurface x) :
    letI := capFilledChartedSpace x d n hn
    capFilledAxisChart x d n hn p∈IsManifold.maximalAtlas (𝓡∂ 4) ∞ (CapFilledCarrier x d n) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact IsManifold.subset_maximalAtlas ⟨Sum.inr p,rfl⟩

def capFilledSmoothTubeImage (p : CapSurface x) : TopologicalSpace.Opens (CapFilledCarrier x d n) :=
  ⟨range (capFullChartMap x d n p),(capFullChartMap_isOpenEmbedding x d n hn p).isOpen_range⟩

def capFilledSmoothTubeHomeomorph (p : CapSurface x) :
    CapSmoothFullDomain x d p ≃ₜ capFilledSmoothTubeImage x d n hn p :=
  (capFullChartMap_isOpenEmbedding x d n hn p).isEmbedding.toHomeomorph

theorem capFullChartMap_smooth (p : CapSurface x) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff NativeCapProductModel (𝓡∂ 4) ∞
      (capFullChartMap x d n p : CapSmoothFullDomain x d p → CapFilledCarrier x d n) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hm : MapsTo (capFullModelEmbedding x d p) univ (capFilledAxisChart x d n hn p).target := by
    intro a _
    rw [capFilledAxisChart_target,capFullModelChart_target]
    exact mem_range_self a
  have hs := (contMDiffOn_symm_of_mem_maximalAtlas (capFilledAxisChart_maximal x d n hn p)).comp_contMDiff
    (capFullModelEmbedding_smooth x d p) (fun a => hm (mem_univ a))
  apply hs.congr
  intro a
  change capFullChartMap x d n p a=(capFilledAxisChart x d n hn p).symm
    (capFullModelEmbedding x d p a)
  rw [←capFilledAxisChart_actual x d n hn p a]
  exact ((capFilledAxisChart x d n hn p).left_inv (by
    rw [capFilledAxisChart_source]
    exact mem_range_self a)).symm

theorem capFilledSmoothTube_inverse_actual (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p) :
    (capFilledSmoothTubeHomeomorph x d n hn p).symm y=
      (capFullModelChart x d p).symm (capFilledAxisChart x d n hn p y.val) := by
  have hf : capFullChartMap x d n p ((capFilledSmoothTubeHomeomorph x d n hn p).symm y)=y.val :=
    congrArg Subtype.val ((capFilledSmoothTubeHomeomorph x d n hn p).apply_symm_apply y)
  rw [←hf,capFilledAxisChart_actual]
  exact ((capFullModelChart x d p).left_inv (mem_univ _)).symm

theorem capFilledSmoothTube_inverse_smooth (p : CapSurface x) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (𝓡∂ 4) NativeCapProductModel ∞ (capFilledSmoothTubeHomeomorph x d n hn p).symm := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hsrc (y : capFilledSmoothTubeImage x d n hn p) :
      y.val∈(capFilledAxisChart x d n hn p).source := by
    rw [capFilledAxisChart_source]
    exact y.property
  have haxis : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞
      (fun y : capFilledSmoothTubeImage x d n hn p => capFilledAxisChart x d n hn p y.val) :=
    (contMDiffOn_of_mem_maximalAtlas (capFilledAxisChart_maximal x d n hn p)).comp_contMDiff
      contMDiff_subtype_val hsrc
  have ht (y : capFilledSmoothTubeImage x d n hn p) :
      capFilledAxisChart x d n hn p y.val∈(capFullModelChart x d p).target := by
    rw [←capFilledAxisChart_target x d n hn p]
    exact (capFilledAxisChart x d n hn p).map_source (hsrc y)
  exact ((capFullModelChart_inverse_smoothOn x d p).comp_contMDiff haxis ht).congr
    (capFilledSmoothTube_inverse_actual x d n hn p)

def capFilledTubeDiffeomorph (p : CapSurface x) :
    letI := capFilledChartedSpace x d n hn
    Diffeomorph NativeCapProductModel (𝓡∂ 4)
      (CapSmoothFullDomain x d p) (capFilledSmoothTubeImage x d n hn p) ∞ := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact
    { toEquiv := (capFilledSmoothTubeHomeomorph x d n hn p).toEquiv
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (capFilledSmoothTubeImage x d n hn p) _).mp
        (capFullChartMap_smooth x d n hn p)
      contMDiff_invFun := capFilledSmoothTube_inverse_smooth x d n hn p }

theorem capFilledTubeDiffeomorph_actual (p : CapSurface x) (a : CapSmoothFullDomain x d p) :
    (capFilledTubeDiffeomorph x d n hn p a).val=capFullChartMap x d n p a := rfl

#print axioms capFullChartMap_smooth
#print axioms capFilledTubeDiffeomorph
end KnotHolonomy.ContractRevision20261109.SourceCapFilledTubeDiffeomorph
