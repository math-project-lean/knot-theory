import KnotHolonomy.ContractRevision20261109.SourceLocalProjectionSmooth
import KnotHolonomy.ContractRevision20261109.SourceCapPuncturedProjection
import KnotHolonomy.ContractRevision20261109.SourceActualCapMembraneCycle

/-! The literal positive deck transformation of the SAME filled cap is
smooth on its full half-space atlas. On every full native tube it is the
actual linear positive normal rotation, including the zero axis. Away
from the axis it is the local inverse of the SAME preserved projection. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapFilledDeckSmooth
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapLocalNativeTube SourceActualCapCyclicCover SourceActualCapPositiveDeck
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFullDiskTransition
open SourceCapFilledChartEmbedding SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph SourceCapFilledTubeDiffeomorph
open SourceCapPuncturedProjection SourceCapSmoothChartReadback SourceActualCapMembraneCycle
open SourceLocalProjectionSmooth SourceActualCapNativeCoverTransition SourceFiniteFourier

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem capFilledPositiveDeck_projection (z : CapFilledCarrier x d n) :
    capBranchedProjection x d n (capFilledPositiveDeck x d n z)=capBranchedProjection x d n z := by
  cases z with
  | inl e => exact congrArg Subtype.val (capPositiveDeck_projection x d n e)
  | inr p => rfl

theorem nativeFullDiskPositiveDeck_smooth :
    ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞
      (nativeFullDiskPositiveDeck n (capLocalNativeRadius x d) :
        capSmoothNormalDisk x d → capSmoothNormalDisk x d) := by
  apply (ContMDiff.subtypeVal_comp_iff (capSmoothNormalDisk x d) _).mp
  exact (nativeNormalRotation (deckRoot n)).contDiff.contMDiff.comp
    (contMDiff_subtype_val (U := capSmoothNormalDisk x d))

theorem capFullTubePositiveDeck_smooth (p : CapSurface x) :
    ContMDiff NativeCapProductModel NativeCapProductModel ∞
      (fun q : CapSmoothFullDomain x d p =>
        (q.1,nativeFullDiskPositiveDeck n (capLocalNativeRadius x d) q.2)) :=
  contMDiff_fst.prodMk ((nativeFullDiskPositiveDeck_smooth x d n).comp contMDiff_snd)

theorem capFilledPositiveDeck_smoothOn_tube (p : CapSurface x) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (capFilledPositiveDeck x d n)
      (capFilledSmoothTubeImage x d n hn p) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  apply smoothOn_of_open_restrict (𝓡∂ 4) (𝓡∂ 4) (capFilledSmoothTubeImage x d n hn p)
  have h := (capFullChartMap_smooth x d n hn p).comp
    ((capFullTubePositiveDeck_smooth x d n p).comp
      (capFilledSmoothTube_inverse_smooth x d n hn p))
  apply h.congr
  intro z
  have hz : capFullChartMap x d n p ((capFilledSmoothTubeHomeomorph x d n hn p).symm z)=z.val :=
    congrArg Subtype.val ((capFilledSmoothTubeHomeomorph x d n hn p).apply_symm_apply z)
  have he := capFilledPositiveDeck_chart x d n hn p
    ((capFilledSmoothTubeHomeomorph x d n hn p).symm z).1
    ((capFilledSmoothTubeHomeomorph x d n hn p).symm z).2
  change capFilledPositiveDeck x d n
    (capFullChartMap x d n p ((capFilledSmoothTubeHomeomorph x d n hn p).symm z)) = _ at he
  rw [hz] at he
  exact he

theorem capFilledPositiveDeck_smoothAt_cover (e : CapCyclicComplementCover x d n) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (capFilledPositiveDeck x d n)
      (capCoverInclusion x d n e) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let f := capProjectionLocalDiffeomorph x d n hn (capPositiveDeck x d n e)
  have hsrc : capFilledPositiveDeck x d n (capCoverInclusion x d n e)∈f.source := by
    change capCoverInclusion x d n (capPositiveDeck x d n e)∈
      (capProjectionLocalDiffeomorph x d n hn (capPositiveDeck x d n e)).source
    rw [capProjectionLocalDiffeomorph_source]
    exact capFilledCoverChart_mem_source x d n _
  exact smooth_of_projection_local_inverse (𝓡∂ 4) (𝓡∂ 4)
    (capBranchedProjection x d n) (capFilledPositiveDeck x d n) f
    (capCoverInclusion x d n e) (capFilledPositiveDeck_continuous x d n hn).continuousAt hsrc
    (capBranchedProjection_eventually_local x d n hn (capPositiveDeck x d n e) _
      (capFilledCoverChart_mem_source x d n _))
    (capFilledPositiveDeck_projection x d n) (capBranchedProjection_smoothAt_cover x d n hn e)

theorem capFilledPositiveDeck_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (capFilledPositiveDeck x d n) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro z
  cases z with
  | inl e => exact capFilledPositiveDeck_smoothAt_cover x d n hn e
  | inr p =>
      have hp : capBranchInclusion x d n p∈capFilledSmoothTubeImage x d n hn p :=
        capBranchPoint_mem_fullChart x d n p
      exact (capFilledPositiveDeck_smoothOn_tube x d n hn p _ hp).contMDiffAt
        ((capFilledSmoothTubeImage x d n hn p).isOpen.mem_nhds hp)

#print axioms capFilledPositiveDeck_smooth
end KnotHolonomy.ContractRevision20261109.SourceCapFilledDeckSmooth
