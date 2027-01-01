import KnotHolonomy.ContractRevision20261109.SourceCapNativeTubeDiffeomorph
import KnotHolonomy.ContractRevision20261109.SourceCapFilledChartedSpace

/-!
The exact model coordinate map used by every filled axis chart is a
diffeomorphism onto its actual open H4 image. Both inverse coordinates
are read from the unchanged original surface chart and normal vector.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapFullModelDiffeomorph
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Geometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube
open SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph SourceCapFilledChartedSpace

section ModelReadback
variable {E H M E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')

theorem smooth_model_of_coordinates (f : M → H')
    (h : ContMDiff I 𝓘(ℝ,E') ∞ (J ∘ f)) : ContMDiff I J ∞ f := by
  have hh : ContMDiffOn I J ∞ (J.symm ∘ (J ∘ f)) univ :=
    J.contMDiffOn_symm.comp h.contMDiffOn (fun a _ => mem_range_self (f a))
  rw [contMDiffOn_univ] at hh
  exact hh.congr (fun a => (J.left_inv (f a)).symm)
end ModelReadback

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capFullModelEmbedding_smooth (p : CapSurface x) :
    ContMDiff NativeCapProductModel (𝓡∂ 4) ∞
      (capFullModelEmbedding x d p : CapSmoothFullDomain x d p → EuclideanHalfSpace 4) := by
  have hb : ContMDiff NativeCapProductModel boundaryModel ∞
      (fun a : CapSmoothFullDomain x d p => capSurfaceChart x d p a.1.val) :=
    (contMDiffOn_of_mem_maximalAtlas (capSurfaceChart_maximal x d p)).comp_contMDiff
      ((contMDiff_subtype_val (U := capSmoothSurfaceOpen x d p)).comp contMDiff_fst)
      (fun a => a.1.property.1)
  have hv : ContMDiff NativeCapProductModel 𝓘(ℝ,E2) ∞
      (fun a : CapSmoothFullDomain x d p => a.2.val) :=
    (contMDiff_subtype_val (U := capSmoothNormalDisk x d)).comp contMDiff_snd
  apply smooth_model_of_coordinates NativeCapProductModel (𝓡∂ 4)
  exact nativeCapModelCoordinates.contDiff.contMDiff.comp
    ((boundaryModel.contMDiff.comp hb).prodMk_space hv)

def capFullModelImage (p : CapSurface x) : TopologicalSpace.Opens (EuclideanHalfSpace 4) :=
  ⟨range (capFullModelEmbedding x d p),(capFullModelEmbedding_isOpenEmbedding x d p).isOpen_range⟩

def capFullModelHomeomorph (p : CapSurface x) :
    CapSmoothFullDomain x d p ≃ₜ capFullModelImage x d p :=
  (capFullModelEmbedding_isOpenEmbedding x d p).isEmbedding.toHomeomorph

theorem capFullModelInverse_model (p : CapSurface x) (y : capFullModelImage x d p) :
    (capSurfaceChart x d p ((capFullModelHomeomorph x d p).symm y).1.val,
      ((capFullModelHomeomorph x d p).symm y).2.val)=
      nativeCapHalfspaceHomeomorph.symm y.val := by
  have hf : capFullModelEmbedding x d p ((capFullModelHomeomorph x d p).symm y)=y.val :=
    congrArg Subtype.val ((capFullModelHomeomorph x d p).apply_symm_apply y)
  have he := congrArg nativeCapHalfspaceHomeomorph.symm hf
  change nativeCapHalfspaceHomeomorph.symm (nativeCapHalfspaceHomeomorph
    (capSurfaceChart x d p ((capFullModelHomeomorph x d p).symm y).1.val,
      ((capFullModelHomeomorph x d p).symm y).2.val))=_ at he
  rw [nativeCapHalfspaceHomeomorph.symm_apply_apply] at he
  exact he

theorem capFullModelInverse_base (p : CapSurface x) (y : capFullModelImage x d p) :
    ((capFullModelHomeomorph x d p).symm y).1.val=
      (capSurfaceChart x d p).symm (nativeCapHalfspaceHomeomorph.symm y.val).1 := by
  have h := congrArg Prod.fst (capFullModelInverse_model x d p y)
  rw [←h]
  exact ((capSurfaceChart x d p).left_inv
    ((capFullModelHomeomorph x d p).symm y).1.property.1).symm

theorem capFullModelInverse_normal (p : CapSurface x) (y : capFullModelImage x d p) :
    ((capFullModelHomeomorph x d p).symm y).2.val=
      (nativeCapHalfspaceHomeomorph.symm y.val).2 :=
  congrArg Prod.snd (capFullModelInverse_model x d p y)

theorem capFullModelInverse_surface_target (p : CapSurface x) (y : capFullModelImage x d p) :
    (nativeCapHalfspaceHomeomorph.symm y.val).1∈(capSurfaceChart x d p).target := by
  have h := congrArg Prod.fst (capFullModelInverse_model x d p y)
  rw [←h]
  exact (capSurfaceChart x d p).map_source
    ((capFullModelHomeomorph x d p).symm y).1.property.1

theorem capFullModelInverse_smooth (p : CapSurface x) :
    ContMDiff (𝓡∂ 4) NativeCapProductModel ∞ (capFullModelHomeomorph x d p).symm := by
  have hm : ContMDiff (𝓡∂ 4) 𝓘(ℝ,E2 × E2) ∞
      (fun y : capFullModelImage x d p => nativeCapModelCoordinates.symm ((𝓡∂ 4) y.val)) :=
    nativeCapModelCoordinates.symm.contDiff.contMDiff.comp
      ((𝓡∂ 4).contMDiff.comp contMDiff_subtype_val)
  have hfirst : ContMDiff (𝓡∂ 4) boundaryModel ∞
      (fun y : capFullModelImage x d p => (nativeCapHalfspaceHomeomorph.symm y.val).1) := by
    apply smooth_model_of_coordinates (𝓡∂ 4) boundaryModel
    exact contDiff_fst.contMDiff.comp hm
  have hb : ContMDiff (𝓡∂ 4) boundaryModel ∞
      (fun y : capFullModelImage x d p =>
        (capSurfaceChart x d p).symm (nativeCapHalfspaceHomeomorph.symm y.val).1) :=
    (contMDiffOn_symm_of_mem_maximalAtlas (capSurfaceChart_maximal x d p)).comp_contMDiff
      hfirst (capFullModelInverse_surface_target x d p)
  apply ContMDiff.prodMk
  · apply (ContMDiff.subtypeVal_comp_iff (capSmoothSurfaceOpen x d p) _).mp
    exact hb.congr (capFullModelInverse_base x d p)
  · apply (ContMDiff.subtypeVal_comp_iff (capSmoothNormalDisk x d) _).mp
    exact (contDiff_snd.contMDiff.comp hm).congr (capFullModelInverse_normal x d p)

def capFullModelDiffeomorph (p : CapSurface x) :
    Diffeomorph NativeCapProductModel (𝓡∂ 4)
      (CapSmoothFullDomain x d p) (capFullModelImage x d p) ∞ where
  toEquiv := (capFullModelHomeomorph x d p).toEquiv
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (capFullModelImage x d p) _).mp
    (capFullModelEmbedding_smooth x d p)
  contMDiff_invFun := capFullModelInverse_smooth x d p

theorem capFullModelDiffeomorph_actual (p : CapSurface x) (a : CapSmoothFullDomain x d p) :
    (capFullModelDiffeomorph x d p a).val=capFullModelEmbedding x d p a := rfl

#print axioms capFullModelEmbedding_smooth
#print axioms capFullModelInverse_smooth
#print axioms capFullModelDiffeomorph
end KnotHolonomy.ContractRevision20261109.SourceCapFullModelDiffeomorph
