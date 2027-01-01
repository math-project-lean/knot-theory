import P053RetainedScalarOrdinary
import P053WholeCoreRefinement

/-! Full original-atlas smoothness of the unchanged GG39b scalar and larger
guard, using the original normalized retained charts and zero extension. -/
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
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalBeta809
open Geometry.GG41Original Geometry.GG41Product
open GG39bOriginalNative GG39bOriginalPartition KnotHolonomy.P002I02
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem transport_offAxis_smooth (β : ℝ) (L : CoreLevels x d) (hL : L.high ≤ 2 + β)
    (f : ActualTwoCapAttachment x d S.completion → ℝ)
    (hf : ∀ j : Normalized809Index x d n S,
      ContDiffOn ℝ ∞ (f ∘ (normalized809Family x d n S hn β j).projection)
        (normalized809Family x d n S hn β j).domain)
    (hk : HasCompactSupport f) (hs : tsupport f ⊆ openCore x d n S L)
    (a : Complement S.completion) :
    letI := S.completion.ambientCharts
    ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (transport x d n S f) a.val := by
  letI := S.completion.ambientCharts
  by_cases h : a.val ∈ tsupport (transport x d n S f)
  · let q : capAttachmentOriginalPiece x d S.completion :=
      ⟨a.val,transport_support_retained x d n S L f hk hs a.val h⟩
    apply transport_ordinary_local x d n S hn β f hf q a.property
    apply (actual950_retained_beta_readback x d S.completion β q).mpr
    change actualAttachedTime d.disk a.val < (1 + β) + 1
    have ht := transport_support x d n S L f hk hs h
    change actualAttachedTime d.disk a.val < L.high at ht
    linarith
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp h)

theorem transport_native_smooth (β : ℝ) (L : CoreLevels x d) (hL : L.high ≤ 2 + β)
    (f : ActualTwoCapAttachment x d S.completion → ℝ)
    (hf : ∀ j : Normalized809Index x d n S,
      ContDiffOn ℝ ∞ (f ∘ (normalized809Family x d n S hn β j).projection)
        (normalized809Family x d n S hn β j).domain)
    (hk : HasCompactSupport f) (hs : tsupport f ⊆ openCore x d n S L)
    (j : OriginalNativeChart S) :
    ContDiffOn ℝ ∞ (transport x d n S f ∘ (originalNativeAtlas S).projection j)
      ((originalNativeAtlas S).domain j) := by
  cases j with
  | inl p => exact transport_normal_smooth x d n S hn β L hL f hf hk hs p
  | inr a =>
      letI := S.completion.ambientCharts
      letI := S.completion.ambientManifold
      intro z hz
      change E4 at z
      apply ContDiffAt.contDiffWithinAt
      let y := originalRegularPoint S a z
      have hy := transport_offAxis_smooth x d n S hn β L hL f hf hk hs y
      have hp := originalNativeProjection_contMDiffAt S (.inr a) ⟨z,hz,y.property⟩
      exact (hy.comp z hp).contDiffAt

variable (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)

theorem sameBandLevels_inside_beta :
    (sameBandLevels x d n S hn anchor B).high ≤ 2 + B.D.charts.beta := by
  have hb : B.D.charts.beta = B.gamma := B.same_beta
  change 2 + 2 * B.gamma / 3 ≤ 2 + B.D.charts.beta
  have hp : (0 : ℝ) < B.gamma := B.gamma_pos
  linarith only [hb,hp]

theorem original_core_scalar_smooth
    (v : GG39bOriginalWhole.CoreIndex x d n S hn anchor B) (j : OriginalNativeChart S) :
    ContDiffOn ℝ ∞
      (GG39bOriginalWhole.scalar x d n S hn anchor B (.inl v) ∘ (originalNativeAtlas S).projection j)
      ((originalNativeAtlas S).domain j) := by
  exact transport_native_smooth x d n S hn B.D.charts.beta
    (sameBandLevels x d n S hn anchor B) (sameBandLevels_inside_beta x d n S hn anchor B)
    (thetaScalar x d n S hn B.D (sameBandLevels x d n S hn anchor B) v)
    (GG39bOriginalNativeLaws.core_all_native_smooth x d n S hn anchor B _ v)
    (thetaScalar_compact x d n S hn B.D _ v)
    ((thetaScalar_support x d n S hn B.D _ v).trans (thetaCutoff x d n S hn B.D _).support) j

theorem original_core_guard_smooth
    (v : GG39bOriginalWhole.CoreIndex x d n S hn anchor B) (j : OriginalNativeChart S) :
    ContDiffOn ℝ ∞
      (GG39bOriginalWhole.largerGuard x d n S hn anchor B (.inl v) ∘ (originalNativeAtlas S).projection j)
      ((originalNativeAtlas S).domain j) := by
  exact transport_native_smooth x d n S hn B.D.charts.beta
    (sameBandLevels x d n S hn anchor B) (sameBandLevels_inside_beta x d n S hn anchor B)
    (thetaGuard x d n S hn B.D (sameBandLevels x d n S hn anchor B) v)
    (GG39bOriginalNativeLaws.guard_all_native_smooth x d n S hn anchor B _ v)
    (thetaGuard_compact x d n S hn B.D _ v)
    ((thetaGuard_support x d n S hn B.D _ v).trans (thetaCutoff x d n S hn B.D _).support) j

#print axioms transport_native_smooth
#print axioms original_core_scalar_smooth
#print axioms original_core_guard_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RetainedScalar
