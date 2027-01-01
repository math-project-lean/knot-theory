import KnotHolonomy.ContractRevision20261109.SourceCapSmoothChartReadback

/-!
The off-axis filled charts read back to the SAME original ball charts via
the actual covering projection. Their coordinate changes are literally
the corresponding original ball changes on the proved overlap.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapCoverChartReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Geometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open SeifertRadialPushIn (ClosedBall4)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCyclicCover SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFilledChartedSpace SourceCapSmoothChartReadback SourceActualBallSmoothAtlas

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capCoverBaseChart (n : ℕ) (e : CapCyclicComplementCover x d n) :
    OpenPartialHomeomorph ClosedBall4 (EuclideanHalfSpace 4) :=
  chartAt (EuclideanHalfSpace 4) (capCoverBallProjection x d n e)

theorem capCoverBaseChart_maximal (n : ℕ) (e : CapCyclicComplementCover x d n) :
    capCoverBaseChart x d n e∈IsManifold.maximalAtlas (𝓡∂ 4) ∞ ClosedBall4 :=
  IsManifold.chart_mem_maximalAtlas _

theorem capFilledCoverChart_inclusion (n : ℕ) (e u : CapCyclicComplementCover x d n) :
    capFilledCoverChart x d n e (capCoverInclusion x d n u)=capCoverLocalChart x d n e u :=
  (capCoverLocalChart x d n e).lift_openEmbedding_apply (capCoverInclusion_isOpenEmbedding x d n)

theorem capFilledCoverChart_source_cover (n : ℕ) (e : CapCyclicComplementCover x d n)
    (z : CapFilledCarrier x d n) (hz : z∈(capFilledCoverChart x d n e).source) :
    z∈range (capCoverInclusion x d n) := by
  obtain ⟨u,hu,he⟩ := hz
  exact ⟨u,he⟩

theorem capFilledCoverChart_projection_source (n : ℕ) (e : CapCyclicComplementCover x d n)
    (z : CapFilledCarrier x d n) (hz : z∈(capFilledCoverChart x d n e).source) :
    capBranchedProjection x d n z∈(capCoverBaseChart x d n e).source := by
  obtain ⟨u,hu,rfl⟩ := hz
  have h := hu.2
  change ((capCoverBallProjection_isLocalHomeomorph x d n).localInverseAt e).symm u∈
    (capCoverBaseChart x d n e).source at h
  rw [IsLocalHomeomorph.localInverseAt_symm] at h
  exact h

theorem capFilledCoverChart_projection_value (n : ℕ) (e : CapCyclicComplementCover x d n)
    (z : CapFilledCarrier x d n) (hz : z∈(capFilledCoverChart x d n e).source) :
    capFilledCoverChart x d n e z=
      capCoverBaseChart x d n e (capBranchedProjection x d n z) := by
  obtain ⟨u,hu,rfl⟩ := hz
  rw [capFilledCoverChart_inclusion]
  change capCoverBaseChart x d n e
    (((capCoverBallProjection_isLocalHomeomorph x d n).localInverseAt e).symm u)=_
  rw [IsLocalHomeomorph.localInverseAt_symm]
  rfl

theorem capFilledCoverChart_projection_inverse (n : ℕ) (e : CapCyclicComplementCover x d n)
    (a : EuclideanHalfSpace 4) (ha : a∈(capFilledCoverChart x d n e).target) :
    capBranchedProjection x d n ((capFilledCoverChart x d n e).symm a)=
      (capCoverBaseChart x d n e).symm a := by
  have hz := (capFilledCoverChart x d n e).map_target ha
  have hv := (capFilledCoverChart_projection_value x d n e _ hz).symm.trans
    ((capFilledCoverChart x d n e).right_inv ha)
  have hi := congrArg (capCoverBaseChart x d n e).symm hv
  rw [(capCoverBaseChart x d n e).left_inv
    (capFilledCoverChart_projection_source x d n e _ hz)] at hi
  exact hi

theorem capFilledCoverChart_target_subset (n : ℕ) (e : CapCyclicComplementCover x d n) :
    (capFilledCoverChart x d n e).target⊆(capCoverBaseChart x d n e).target := by
  intro a ha
  have hz := (capFilledCoverChart x d n e).map_target ha
  have hv := (capFilledCoverChart_projection_value x d n e _ hz).symm.trans
    ((capFilledCoverChart x d n e).right_inv ha)
  have ht := (capCoverBaseChart x d n e).map_source
    (capFilledCoverChart_projection_source x d n e _ hz)
  rwa [hv] at ht

theorem capCoverChartTransition_smoothOn (n : ℕ)
    (e f : CapCyclicComplementCover x d n) :
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞
      ((capFilledCoverChart x d n e).symm.trans (capFilledCoverChart x d n f))
      ((capFilledCoverChart x d n e).symm.trans (capFilledCoverChart x d n f)).source := by
  let D := ((capFilledCoverChart x d n e).symm.trans (capFilledCoverChart x d n f)).source
  have he : D⊆(capCoverBaseChart x d n e).target :=
    fun a ha => capFilledCoverChart_target_subset x d n e ha.1
  have hf : MapsTo (capCoverBaseChart x d n e).symm D (capCoverBaseChart x d n f).source := by
    intro a ha
    rw [←capFilledCoverChart_projection_inverse x d n e a ha.1]
    exact capFilledCoverChart_projection_source x d n f _ ha.2
  have hs := (contMDiffOn_of_mem_maximalAtlas (capCoverBaseChart_maximal x d n f)).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas (capCoverBaseChart_maximal x d n e)).mono he) hf
  apply hs.congr
  intro a ha
  change capFilledCoverChart x d n f ((capFilledCoverChart x d n e).symm a)=_
  rw [capFilledCoverChart_projection_value x d n f ((capFilledCoverChart x d n e).symm a) ha.2,
    capFilledCoverChart_projection_inverse x d n e a ha.1]
  rfl

theorem capCoverChartTransition_contDiffOn (n : ℕ)
    (e f : CapCyclicComplementCover x d n) :
    ContDiffOn ℝ ∞
      ((𝓡∂ 4) ∘ ((capFilledCoverChart x d n e).symm.trans (capFilledCoverChart x d n f)) ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹'
        ((capFilledCoverChart x d n e).symm.trans (capFilledCoverChart x d n f)).source ∩ range (𝓡∂ 4)) :=
  model_extended_contDiffOn_of_smoothOn (𝓡∂ 4) (capCoverChartTransition_smoothOn x d n e f)

#print axioms capFilledCoverChart_projection_inverse
#print axioms capCoverChartTransition_smoothOn
end KnotHolonomy.ContractRevision20261109.SourceCapCoverChartReadback
