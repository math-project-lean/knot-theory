import KnotHolonomy.ContractRevision20261109.SourceCapCoverChartReadback

/-!
The ACTUAL axis-to-off-axis change is smooth on its actual overlap. Its
normal component is nonzero because the target lies in the original
unbranched cover, and the same radius-preserving q_n is smooth there.
No smoothness of q_n at zero is used.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapAxisCoverCompatibility
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Geometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCyclicCover SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledProjectionNeighborhood
open SourceCapFilledChartedSpace SourceCapSmoothChartReadback SourceCapCoverChartReadback
open SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph SourceActualBallSmoothAtlas

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capFilledAxisChart_target (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    (capFilledAxisChart x d n hn p).target=(capFullModelChart x d p).target := by
  simp only [capFilledAxisChart,OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target,capFilledTubeChart_source,preimage_univ,inter_univ]

theorem capFilledAxisChart_inverse (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (a : EuclideanHalfSpace 4) :
    (capFilledAxisChart x d n hn p).symm a=
      capFullChartMap x d n p ((capFullModelChart x d p).symm a) := rfl

theorem capFilledAxisChart_projection_inverse (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (a : EuclideanHalfSpace 4) :
    capBranchedProjection x d n ((capFilledAxisChart x d n hn p).symm a)=
      capLocalNativeTube x d p
        (capFullLocalProductCover x d n p ((capFullModelChart x d p).symm a)) := by
  rw [capFilledAxisChart_inverse,capBranchedProjection_chart]

theorem capFullChart_normal_ne_zero_of_cover (n : ℕ) (p : CapSurface x)
    (a : CapFullChartDomain x d p)
    (ha : capFullChartMap x d n p a∈range (capCoverInclusion x d n)) : a.2.val≠0 := by
  intro hz
  obtain ⟨e,he⟩ := ha
  have hf : capFullChartMap x d n p a=capBranchInclusion x d n a.1.val := by
    unfold capFullChartMap
    rw [dif_pos hz]
  exact capCoverInclusion_ne_branch x d n e a.1.val (he.trans hf)

theorem capFullLocalProductCover_smoothAt (n : ℕ) (p : CapSurface x)
    (a : CapFullChartDomain x d p) (ha : a.2.val≠0) :
    ContMDiffAt NativeCapProductModel NativeCapProductModel ∞ (capFullLocalProductCover x d n p) a := by
  apply ContMDiffAt.prodMk
  · exact contMDiffAt_fst
  · apply (ContMDiffAt.subtypeVal_comp_iff (capSmoothNormalDisk x d) _ _).mp
    change ContMDiffAt NativeCapProductModel 𝓘(ℝ,E2) ∞
      (fun b : CapFullChartDomain x d p => coverMap n b.2.val) a
    have hc : ContMDiffAt 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ (coverMap n) a.2.val :=
      (coverMap_contDiffAt n ha).contMDiffAt
    have hi : ContMDiffAt NativeCapProductModel 𝓘(ℝ,E2) ∞
        (fun b : CapFullChartDomain x d p => b.2.val) a :=
      (contMDiff_subtype_val (U := capSmoothNormalDisk x d)).contMDiffAt.comp a contMDiffAt_snd
    exact hc.comp (g := coverMap n) (f := fun b : CapFullChartDomain x d p => b.2.val) a hi

theorem capAxisCoverTransition_nonzero (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (e : CapCyclicComplementCover x d n) (a : EuclideanHalfSpace 4)
    (ha : a∈((capFilledAxisChart x d n hn p).symm.trans (capFilledCoverChart x d n e)).source) :
    ((capFullModelChart x d p).symm a).2.val≠0 :=
  capFullChart_normal_ne_zero_of_cover x d n p _
    (capFilledCoverChart_source_cover x d n e _ ha.2)

theorem capAxisCoverTransition_smoothOn (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (e : CapCyclicComplementCover x d n) :
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞
      ((capFilledAxisChart x d n hn p).symm.trans (capFilledCoverChart x d n e))
      ((capFilledAxisChart x d n hn p).symm.trans (capFilledCoverChart x d n e)).source := by
  let D := ((capFilledAxisChart x d n hn p).symm.trans (capFilledCoverChart x d n e)).source
  have hm : ContMDiffOn (𝓡∂ 4) NativeCapProductModel ∞ (capFullModelChart x d p).symm D :=
    (capFullModelChart_inverse_smoothOn x d p).mono (fun a ha => by
      have h := ha.1
      change a∈(capFilledAxisChart x d n hn p).target at h
      rwa [capFilledAxisChart_target] at h)
  have hq : ContMDiffOn (𝓡∂ 4) NativeCapProductModel ∞
      (fun a => capFullLocalProductCover x d n p ((capFullModelChart x d p).symm a)) D :=
    fun a ha => (capFullLocalProductCover_smoothAt x d n p _
      (capAxisCoverTransition_nonzero x d n hn p e a ha)).comp_contMDiffWithinAt a (hm a ha)
  have ht := (capLocalNativeTube_smooth x d p).comp_contMDiffOn hq
  have hb : MapsTo
      (fun a => capLocalNativeTube x d p
        (capFullLocalProductCover x d n p ((capFullModelChart x d p).symm a)))
      D (capCoverBaseChart x d n e).source := by
    intro a ha
    change capLocalNativeTube x d p
      (capFullLocalProductCover x d n p ((capFullModelChart x d p).symm a))∈
        (capCoverBaseChart x d n e).source
    rw [←capFilledAxisChart_projection_inverse x d n hn p a]
    exact capFilledCoverChart_projection_source x d n e _ ha.2
  apply ((contMDiffOn_of_mem_maximalAtlas (capCoverBaseChart_maximal x d n e)).comp ht hb).congr
  intro a ha
  change capFilledCoverChart x d n e ((capFilledAxisChart x d n hn p).symm a)=_
  rw [capFilledCoverChart_projection_value x d n e ((capFilledAxisChart x d n hn p).symm a) ha.2,
    capFilledAxisChart_projection_inverse]
  rfl

#print axioms capFullLocalProductCover_smoothAt
#print axioms capAxisCoverTransition_smoothOn
end KnotHolonomy.ContractRevision20261109.SourceCapAxisCoverCompatibility
