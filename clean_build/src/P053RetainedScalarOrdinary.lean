import P053RetainedScalarNormal

/-! The unchanged retained scalar readback is smooth at every physical
regular point. The actual ordinary chart and its original inverse are used. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RetainedScalar
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.OriginalBeta809 Geometry.GG06.Rescue809 Registry809
open GG39bOriginalNative GG39bOriginalPartition KnotHolonomy.P002I02
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem ordinary_transport_readback
    (f : ActualTwoCapAttachment x d S.completion → ℝ)
    (q : capAttachmentOriginalPiece x d S.completion)
    (z : E4) (hz : z ∈ (retained949RegularChart x d n S q).domain) :
    transport x d n S f (retained949OrdinaryParameter x d n S q z) =
      f ((retained949RegularChart x d n S q).projection z) := by
  obtain ⟨_,r,hr,hp⟩ := retained949_ordinary_parameter_readback x d n S q z hz
  rw [hr,hp]
  exact transport_at_retained x d n S f r

theorem transport_ordinary_local (β : ℝ)
    (f : ActualTwoCapAttachment x d S.completion → ℝ)
    (hf : ∀ j : Normalized809Index x d n S,
      ContDiffOn ℝ ∞ (f ∘ (normalized809Family x d n S hn β j).projection)
        (normalized809Family x d n S hn β j).domain)
    (q : capAttachmentOriginalPiece x d S.completion)
    (hq : q.val ∉ Set.range (Completion.surfaceMap d.disk))
    (hβ : copy x d n S q ∈ actual950RetainedBetaImage x d S.completion β) :
    letI := S.completion.ambientCharts
    ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (transport x d n S f) q.val := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let e := retained949RegularCoordinate x d n S q
  let C := retained949RegularChart x d n S q
  let E := retained949OrdinaryParameter x d n S q
  have ht : copy x d n S q ∈ e.target := by
    change copy x d n S q ∈ (retained949RegularCoordinate x d n S q).target
    rw [retained949_regular_range]
    refine ⟨q,⟨mem_chart_source E4 q,?_⟩,rfl⟩
    exact fun h => hq ((actualTwoCapDivisor_original_readback x d S.completion q).mp h)
  let c := e.symm (copy x d n S q)
  have hc : c ∈ C.domain := e.map_target ht
  have hec : C.projection c = copy x d n S q := e.right_inv ht
  obtain ⟨hcE,r,hrE,hrC⟩ := retained949_ordinary_parameter_readback x d n S q c hc
  have hr : r = q := (copy_isOpenEmbedding x d n S).injective (hrC.symm.trans hec)
  have hpE : E c = q.val := hrE.trans (congrArg Subtype.val hr)
  have hs := ordinary_unframe_smooth x d n S hn β f hf q ⟨c,hc⟩ (hec.symm ▸ hβ)
  have hread : (transport x d n S f ∘ E) =ᶠ[𝓝 c] (f ∘ C.projection) := by
    filter_upwards [C.domain_open.mem_nhds hc] with z hz
    exact ordinary_transport_readback x d n S f q z hz
  have hparam : ContDiffAt ℝ ∞ (transport x d n S f ∘ E) c :=
    hs.congr_of_eventuallyEq hread
  have htarget : q.val ∈ E.target := hpE ▸ E.map_source hcE
  have hcinv : E.symm q.val = c := by
    rw [← hpE]
    exact E.left_inv hcE
  have hparamM : ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,ℝ) ∞ (transport x d n S f ∘ E) c :=
    hparam.contMDiffAt
  have hcomp := (hcinv.symm ▸ hparamM).comp q.val
    (E.contMDiffOn_invFun.contMDiffAt (E.open_target.mem_nhds htarget))
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [E.open_target.mem_nhds htarget] with a ha
  exact congrArg (transport x d n S f) (E.right_inv ha).symm

#print axioms ordinary_transport_readback
#print axioms transport_ordinary_local
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RetainedScalar
