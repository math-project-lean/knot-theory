import KnotHolonomy.ContractRevision20261109.SourceCapFullModelDiffeomorph

/-!
The original topological model/tube charts retain their exact functions and
source/target sets and now have proved smooth directions. These are actual
readbacks to the maps already used to define the filled charts.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapSmoothChartReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Geometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open SurfaceLocalGeometry
open SeifertRadialPushIn (ClosedBall4)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapLocalNativeTube SourceCapBranchedCarrier
open SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph SourceCapFullModelDiffeomorph
open SourceCapFilledProjectionNeighborhood SourceCapFilledChartedSpace
open SourceActualBallSmoothAtlas

section OpenReadback
variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')

theorem smoothOn_of_open_restrict (U : TopologicalSpace.Opens M) (f : M → N)
    (h : ContMDiff I J ∞ (fun u : U => f u.val)) : ContMDiffOn I J ∞ f U := by
  intro y hy
  exact ((contMDiffAt_subtype_iff (U := U) (x := ⟨y,hy⟩)).mp (h ⟨y,hy⟩)).contMDiffWithinAt
end OpenReadback

theorem model_extended_contDiffOn_of_smoothOn
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {f : H → H} {s : Set H}
    (hf : ContMDiffOn I I ∞ f s) :
    ContDiffOn ℝ ∞ (I ∘ f ∘ I.symm) (I.symm ⁻¹' s ∩ range I) := by
  have hi : ContMDiffOn 𝓘(ℝ,E) I ∞ I.symm (I.symm ⁻¹' s ∩ range I) :=
    I.contMDiffOn_symm.mono (fun _ h => h.2)
  exact (I.contMDiff.comp_contMDiffOn (hf.comp hi (fun _ h => h.1))).contDiffOn

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capFullModelChart_target (p : CapSurface x) :
    (capFullModelChart x d p).target=range (capFullModelEmbedding x d p) := by
  simp only [capFullModelChart,IsOpenEmbedding.toOpenPartialHomeomorph_target]

theorem capFullModelChart_inverse_actual (p : CapSurface x) (y : capFullModelImage x d p) :
    (capFullModelChart x d p).symm y.val=(capFullModelHomeomorph x d p).symm y := by
  apply (capFullModelEmbedding_isOpenEmbedding x d p).injective
  have hy : y.val∈(capFullModelChart x d p).target := by
    rw [capFullModelChart_target]
    exact y.property
  exact ((capFullModelChart x d p).right_inv hy).trans
    (congrArg Subtype.val ((capFullModelHomeomorph x d p).apply_symm_apply y)).symm

theorem capFullModelChart_inverse_smoothOn (p : CapSurface x) :
    ContMDiffOn (𝓡∂ 4) NativeCapProductModel ∞
      (capFullModelChart x d p).symm (capFullModelChart x d p).target := by
  rw [capFullModelChart_target]
  exact smoothOn_of_open_restrict (𝓡∂ 4) NativeCapProductModel (capFullModelImage x d p)
    (capFullModelChart x d p).symm
    ((capFullModelInverse_smooth x d p).congr (capFullModelChart_inverse_actual x d p))

def capFullModelPartialDiffeomorph (p : CapSurface x) :
    PartialDiffeomorph NativeCapProductModel (𝓡∂ 4)
      (CapFullChartDomain x d p) (EuclideanHalfSpace 4) ∞ where
  toPartialEquiv := (capFullModelChart x d p).toPartialEquiv
  open_source := (capFullModelChart x d p).open_source
  open_target := (capFullModelChart x d p).open_target
  contMDiffOn_toFun := (capFullModelEmbedding_smooth x d p).contMDiffOn
  contMDiffOn_invFun := capFullModelChart_inverse_smoothOn x d p

theorem capBaseTubeChart_inverse_actual (p : CapSurface x) (y : capSmoothLocalTubeImage x d p) :
    (capBaseTubeChart x d p).symm y.val=(capSmoothLocalTubeHomeomorph x d p).symm y := by
  apply (capLocalNativeTube_isOpenEmbedding x d p).injective
  have hy : y.val∈(capBaseTubeChart x d p).target := by
    rw [capBaseTubeChart_target]
    exact y.property
  exact ((capBaseTubeChart x d p).right_inv hy).trans
    (congrArg Subtype.val ((capSmoothLocalTubeHomeomorph x d p).apply_symm_apply y)).symm

theorem capBaseTubeChart_inverse_smoothOn (p : CapSurface x) :
    ContMDiffOn (𝓡∂ 4) NativeCapProductModel ∞
      (capBaseTubeChart x d p).symm (capBaseTubeChart x d p).target := by
  rw [capBaseTubeChart_target]
  exact smoothOn_of_open_restrict (𝓡∂ 4) NativeCapProductModel (capSmoothLocalTubeImage x d p)
    (capBaseTubeChart x d p).symm
    ((capSmoothLocalTube_inverse_smooth x d p).congr (capBaseTubeChart_inverse_actual x d p))

def capBaseTubePartialDiffeomorph (p : CapSurface x) :
    PartialDiffeomorph NativeCapProductModel (𝓡∂ 4)
      (CapFullChartDomain x d p) ClosedBall4 ∞ where
  toPartialEquiv := (capBaseTubeChart x d p).toPartialEquiv
  open_source := (capBaseTubeChart x d p).open_source
  open_target := (capBaseTubeChart x d p).open_target
  contMDiffOn_toFun := (capLocalNativeTube_smooth x d p).contMDiffOn
  contMDiffOn_invFun := capBaseTubeChart_inverse_smoothOn x d p

#print axioms capFullModelPartialDiffeomorph
#print axioms capBaseTubePartialDiffeomorph
#print axioms model_extended_contDiffOn_of_smoothOn
end KnotHolonomy.ContractRevision20261109.SourceCapSmoothChartReadback
