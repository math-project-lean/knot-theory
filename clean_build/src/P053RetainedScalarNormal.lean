import P053RetainedScalarUnframe

/-! Scalar readback on every original full normal uniformizer, including
the axis. Off the original compact support the same zero extension is used. -/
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
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.OriginalBeta809 Geometry.GG06.Rescue809 Registry809
open GG39bOriginalNative GG39bOriginalPartition KnotHolonomy.P002I02
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem normal_projection_readback (p : Completion.Surface d.disk)
    (bp z : retained949Domain x d n S p) :
    (retained949Chart x d n hn S p bp).projection z =
      copy x d n S ⟨uniformizingMap S.completion n (S.atlas.charts p).chart z,z.property.2⟩ := by
  simp only [retained949Chart,retained949Projection,native949Extend,dif_pos z.property]
  rfl

theorem normal_transport_readback
    (f : ActualTwoCapAttachment x d S.completion → ℝ)
    (p : Completion.Surface d.disk) (bp z : retained949Domain x d n S p) :
    transport x d n S f (uniformizingMap S.completion n (S.atlas.charts p).chart z) =
      f ((retained949Chart x d n hn S p bp).projection z) := by
  rw [normal_projection_readback]
  exact transport_at_retained x d n S f
    ⟨uniformizingMap S.completion n (S.atlas.charts p).chart z,z.property.2⟩

theorem transport_support_retained (L : CoreLevels x d)
    (f : ActualTwoCapAttachment x d S.completion → ℝ)
    (hk : HasCompactSupport f) (hs : tsupport f ⊆ openCore x d n S L)
    (a : Completion.Ambient d.disk) (ha : a ∈ tsupport (transport x d n S f)) :
    a ∈ capAttachmentOriginalPiece x d S.completion := by
  letI := S.completion.ambientT2
  obtain ⟨p,hp,he⟩ := (retained_compact x d n S L f hk hs).tsupport_extend_zero_subset
    continuous_subtype_val ha
  exact he ▸ p.property

theorem transport_normal_smooth (β : ℝ) (L : CoreLevels x d) (hL : L.high ≤ 2 + β)
    (f : ActualTwoCapAttachment x d S.completion → ℝ)
    (hf : ∀ j : Normalized809Index x d n S,
      ContDiffOn ℝ ∞ (f ∘ (normalized809Family x d n S hn β j).projection)
        (normalized809Family x d n S hn β j).domain)
    (hk : HasCompactSupport f) (hs : tsupport f ⊆ openCore x d n S L)
    (p : Completion.Surface d.disk) :
    ContDiffOn ℝ ∞ (transport x d n S f ∘ uniformizingMap S.completion n (S.atlas.charts p).chart)
      (uniformizingSource S.completion n (S.atlas.charts p).chart) := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  let U := uniformizingMap S.completion n (S.atlas.charts p).chart
  by_cases h : U z ∈ tsupport (transport x d n S f)
  · have hret := transport_support_retained x d n S L f hk hs (U z) h
    let bp : retained949Domain x d n S p := ⟨z,⟨hz,hret⟩⟩
    have hb : (retained949Chart x d n hn S p bp).projection bp ∈
        actual950RetainedBetaImage x d S.completion β := by
      rw [normal_projection_readback]
      apply (actual950_retained_beta_readback x d S.completion β _).mpr
      change actualAttachedTime d.disk (U z) < (1 + β) + 1
      have ht := transport_support x d n S L f hk hs h
      change actualAttachedTime d.disk (U z) < L.high at ht
      linarith
    have hp := normal_unframe_smooth x d n S hn β f hf p bp hb
    apply hp.congr_of_eventuallyEq
    filter_upwards [(retained949Chart x d n hn S p bp).domain_open.mem_nhds bp.property] with y hy
    exact normal_transport_readback x d n S hn f p bp ⟨y,hy⟩
  · have hc : ContinuousAt U z := (originalNativeProjection_continuous S (.inl p)).continuousAt
        ((originalNativeDomain_open S (.inl p)).mem_nhds hz)
    have he : (transport x d n S f ∘ U) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
      have hcl : IsClosed (tsupport (transport x d n S f)) := isClosed_closure
      filter_upwards [hc.eventually (hcl.isOpen_compl.mem_nhds h)] with y hy
      change transport x d n S f (U y) = 0
      by_contra hnz
      exact hy (subset_tsupport _ hnz)
    exact contDiffAt_const.congr_of_eventuallyEq he

#print axioms normal_projection_readback
#print axioms transport_normal_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RetainedScalar
