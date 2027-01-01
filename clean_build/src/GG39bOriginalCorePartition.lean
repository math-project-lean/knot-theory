import GG39bOriginalNativeCutoff
import GG39bCorePhase

/-! Finite original-A core pieces obtained from the literal same-D7 native
GC10 weights, with a strictly larger compact native guard. Every extension is
through the actual retained open inclusion, never through a branch-deleting
regular-locus replacement. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1600000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalPartition
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open GG39bOriginalNative
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (D7 : GG07Data x d n S hn) (L : CoreLevels x d)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

abbrev Index := GG39bNativeCore.index x d n S hn D7

def thetaScalar (i : Index x d n S hn D7) (y : ActualTwoCapAttachment x d S.completion) : ℝ :=
  GG39bPhase.core ((thetaCutoff x d n S hn D7 L).scalar y)*GG39bNativeCore.scalar x d n S hn D7 i y
def thetaGuard (i : Index x d n S hn D7) (y : ActualTwoCapAttachment x d S.completion) : ℝ :=
  GG39bPhase.coreGuard ((thetaCutoff x d n S hn D7 L).scalar y)*GG39bNativeCore.guard x d n S hn D7 i y

theorem thetaScalar_continuous (i : Index x d n S hn D7) : Continuous (thetaScalar x d n S hn D7 L i) :=
  (GG39bPhase.core_smooth.continuous.comp (thetaCutoff x d n S hn D7 L).continuous).mul
    (GG39bNativeWeights.scalar_continuous _ i)
theorem thetaGuard_continuous (i : Index x d n S hn D7) : Continuous (thetaGuard x d n S hn D7 L i) :=
  (GG39bPhase.coreGuard_smooth.continuous.comp (thetaCutoff x d n S hn D7 L).continuous).mul
    (GG39bNativeWeights.guard_continuous _ i)

theorem thetaScalar_support (i : Index x d n S hn D7) :
    tsupport (thetaScalar x d n S hn D7 L i)⊆tsupport (thetaCutoff x d n S hn D7 L).scalar := by
  intro y hy
  have hh := GG39bPhase.core_support _ (thetaCutoff x d n S hn D7 L).continuous (tsupport_mul_subset_left hy)
  apply subset_closure
  intro h0
  change (1/4 : ℝ)≤_ at hh
  rw [h0] at hh
  norm_num at hh

theorem thetaGuard_support (i : Index x d n S hn D7) :
    tsupport (thetaGuard x d n S hn D7 L i)⊆tsupport (thetaCutoff x d n S hn D7 L).scalar := by
  intro y hy
  have hh := GG39bPhase.coreGuard_support _ (thetaCutoff x d n S hn D7 L).continuous (tsupport_mul_subset_left hy)
  apply subset_closure
  intro h0
  change (1/16 : ℝ)≤_ at hh
  rw [h0] at hh
  norm_num at hh

theorem thetaScalar_compact (i : Index x d n S hn D7) : HasCompactSupport (thetaScalar x d n S hn D7 L i) :=
  (thetaCutoff x d n S hn D7 L).compact.of_isClosed_subset isClosed_closure (thetaScalar_support x d n S hn D7 L i)
theorem thetaGuard_compact (i : Index x d n S hn D7) : HasCompactSupport (thetaGuard x d n S hn D7 L i) :=
  (thetaCutoff x d n S hn D7 L).compact.of_isClosed_subset isClosed_closure (thetaGuard_support x d n S hn D7 L i)

theorem thetaScalar_native_smooth (i : Index x d n S hn D7) (j : Fin D7.charts.finite.size) :
    ContDiffOn ℝ ∞ (thetaScalar x d n S hn D7 L i ∘ ((actual1085Atlas x d n S hn D7).chart j).projection)
      ((actual1085Atlas x d n S hn D7).chart j).domain :=
  (GG39bPhase.core_smooth.comp_contDiffOn ((thetaCutoff x d n S hn D7 L).smooth j)).mul
    (GG39bNativeWeights.scalar_smooth _ i j)
theorem thetaGuard_native_smooth (i : Index x d n S hn D7) (j : Fin D7.charts.finite.size) :
    ContDiffOn ℝ ∞ (thetaGuard x d n S hn D7 L i ∘ ((actual1085Atlas x d n S hn D7).chart j).projection)
      ((actual1085Atlas x d n S hn D7).chart j).domain :=
  (GG39bPhase.coreGuard_smooth.comp_contDiffOn ((thetaCutoff x d n S hn D7 L).smooth j)).mul
    (GG39bNativeWeights.guard_smooth _ i j)

theorem theta_square_sum (y : ActualTwoCapAttachment x d S.completion) :
    ∑ i,thetaScalar x d n S hn D7 L i y^2=GG39bPhase.core ((thetaCutoff x d n S hn D7 L).scalar y)^2 := by
  simp only [thetaScalar,mul_pow,←Finset.mul_sum,GG39bNativeCore.square_sum,mul_one]

theorem theta_guard_one_nhds (i : Index x d n S hn D7) :
    ∀ᶠ y in 𝓝ˢ (tsupport (thetaScalar x d n S hn D7 L i)),thetaGuard x d n S hn D7 L i y=1 := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro y hy
  have hp := (GG39bPhase.core_guard_one_nhds _ (thetaCutoff x d n S hn D7 L).continuous).filter_mono
    (nhds_le_nhdsSet (tsupport_mul_subset_left hy))
  have hq := (GG39bNativeCore.guard_one_nhds x d n S hn D7 i).filter_mono
    (nhds_le_nhdsSet (tsupport_mul_subset_right hy))
  filter_upwards [hp,hq] with z hpz hqz
  simp only [thetaGuard,hpz,hqz,mul_one]

/-- Literal retained inclusion followed by zero extension to all of A. -/
def transport (f : ActualTwoCapAttachment x d S.completion→ℝ) : Completion.Ambient d.disk→ℝ :=
  Subtype.val.extend (f ∘ copy x d n S) 0

theorem transport_at_retained (f : ActualTwoCapAttachment x d S.completion→ℝ)
    (p : capAttachmentOriginalPiece x d S.completion) :
    transport x d n S f p.val=f (copy x d n S p) :=
  Subtype.val_injective.extend_apply _ _ p

theorem retained_compact (f : ActualTwoCapAttachment x d S.completion→ℝ)
    (hf : HasCompactSupport f) (hs : tsupport f⊆openCore x d n S L) :
    HasCompactSupport (f ∘ copy x d n S) := by
  have hc := (copy_isOpenEmbedding x d n S).isEmbedding.isInducing.isCompact_preimage'
    hf (hs.trans (image_subset_range _ _))
  exact hc.of_isClosed_subset isClosed_closure
    (tsupport_comp_subset_preimage _ (copy_isOpenEmbedding x d n S).continuous)

theorem transport_continuous (f : ActualTwoCapAttachment x d S.completion→ℝ)
    (hf : Continuous f) (hk : HasCompactSupport f) (hs : tsupport f⊆openCore x d n S L) :
    Continuous (transport x d n S f) := by
  letI : T2Space (Completion.Ambient d.disk) := S.completion.ambientT2
  exact HasCompactSupport.continuous_extend_zero (capAttachmentOriginalPiece x d S.completion).isOpen
    (hf.comp (copy_isOpenEmbedding x d n S).continuous) (retained_compact x d n S L f hk hs)

theorem transport_compact (f : ActualTwoCapAttachment x d S.completion→ℝ)
    (hk : HasCompactSupport f) (hs : tsupport f⊆openCore x d n S L) :
    HasCompactSupport (transport x d n S f) := by
  letI : T2Space (Completion.Ambient d.disk) := S.completion.ambientT2
  exact (retained_compact x d n S L f hk hs).extend_zero continuous_subtype_val

def scalar (i : Index x d n S hn D7) : Completion.Ambient d.disk→ℝ :=
  transport x d n S (thetaScalar x d n S hn D7 L i)
def guard (i : Index x d n S hn D7) : Completion.Ambient d.disk→ℝ :=
  transport x d n S (thetaGuard x d n S hn D7 L i)

theorem scalar_continuous (i : Index x d n S hn D7) : Continuous (scalar x d n S hn D7 L i) :=
  transport_continuous x d n S L _ (thetaScalar_continuous x d n S hn D7 L i)
    (thetaScalar_compact x d n S hn D7 L i)
    ((thetaScalar_support x d n S hn D7 L i).trans (thetaCutoff x d n S hn D7 L).support)
theorem guard_continuous (i : Index x d n S hn D7) : Continuous (guard x d n S hn D7 L i) :=
  transport_continuous x d n S L _ (thetaGuard_continuous x d n S hn D7 L i)
    (thetaGuard_compact x d n S hn D7 L i)
    ((thetaGuard_support x d n S hn D7 L i).trans (thetaCutoff x d n S hn D7 L).support)
theorem scalar_compact (i : Index x d n S hn D7) : HasCompactSupport (scalar x d n S hn D7 L i) :=
  transport_compact x d n S L _ (thetaScalar_compact x d n S hn D7 L i)
    ((thetaScalar_support x d n S hn D7 L i).trans (thetaCutoff x d n S hn D7 L).support)
theorem guard_compact (i : Index x d n S hn D7) : HasCompactSupport (guard x d n S hn D7 L i) :=
  transport_compact x d n S L _ (thetaGuard_compact x d n S hn D7 L i)
    ((thetaGuard_support x d n S hn D7 L i).trans (thetaCutoff x d n S hn D7 L).support)

theorem scalar_native_readback (i : Index x d n S hn D7) (j : Fin D7.charts.finite.size)
    (z : E4) (p : capAttachmentOriginalPiece x d S.completion)
    (hz : copy x d n S p=((actual1085Atlas x d n S hn D7).chart j).projection z) :
    scalar x d n S hn D7 L i p.val=
      thetaScalar x d n S hn D7 L i (((actual1085Atlas x d n S hn D7).chart j).projection z) := by
  rw [scalar,transport_at_retained,hz]
theorem guard_native_readback (i : Index x d n S hn D7) (j : Fin D7.charts.finite.size)
    (z : E4) (p : capAttachmentOriginalPiece x d S.completion)
    (hz : copy x d n S p=((actual1085Atlas x d n S hn D7).chart j).projection z) :
    guard x d n S hn D7 L i p.val=
      thetaGuard x d n S hn D7 L i (((actual1085Atlas x d n S hn D7).chart j).projection z) := by
  rw [guard,transport_at_retained,hz]

theorem core_square_sum (a : Completion.Ambient d.disk) :
    ∑ i,scalar x d n S hn D7 L i a^2=GG39bPhase.core (originalCutoff x d n S hn D7 L a)^2 := by
  classical
  by_cases h : ∃ p : capAttachmentOriginalPiece x d S.completion,p.val=a
  · obtain ⟨p,rfl⟩ := h
    simp only [scalar,transport_at_retained,originalCutoff_at_retained]
    exact theta_square_sum x d n S hn D7 L _
  · simp only [scalar,transport,Function.extend_apply' _ _ a h,Pi.zero_apply,zero_pow (by decide : 2≠0),Finset.sum_const_zero]
    rw [originalCutoff,Function.extend_apply' _ _ a h,Pi.zero_apply,GG39bPhase.core_zero (by norm_num)]
    norm_num


theorem transport_support (f : ActualTwoCapAttachment x d S.completion→ℝ)
    (hk : HasCompactSupport f) (hs : tsupport f⊆openCore x d n S L) :
    tsupport (transport x d n S f)⊆{a | actualAttachedTime d.disk a<L.high} := by
  letI : T2Space (Completion.Ambient d.disk) := S.completion.ambientT2
  intro a ha
  obtain ⟨p,hp,rfl⟩ := (retained_compact x d n S L f hk hs).tsupport_extend_zero_subset continuous_subtype_val ha
  have hθ := tsupport_comp_subset_preimage f (copy_isOpenEmbedding x d n S).continuous hp
  obtain ⟨q,hq,heq⟩ := hs hθ
  have he := (copy_isOpenEmbedding x d n S).injective heq
  change actualAttachedTime d.disk q.val<L.high at hq
  change actualAttachedTime d.disk p.val<L.high
  exact he ▸ hq

theorem scalar_support (i : Index x d n S hn D7) :
    tsupport (scalar x d n S hn D7 L i)⊆{a | actualAttachedTime d.disk a<L.high} :=
  transport_support x d n S L _ (thetaScalar_compact x d n S hn D7 L i)
    ((thetaScalar_support x d n S hn D7 L i).trans (thetaCutoff x d n S hn D7 L).support)
theorem guard_support (i : Index x d n S hn D7) :
    tsupport (guard x d n S hn D7 L i)⊆{a | actualAttachedTime d.disk a<L.high} :=
  transport_support x d n S L _ (thetaGuard_compact x d n S hn D7 L i)
    ((thetaGuard_support x d n S hn D7 L i).trans (thetaCutoff x d n S hn D7 L).support)

theorem guard_one_nhds (i : Index x d n S hn D7) :
    ∀ᶠ a in 𝓝ˢ (tsupport (scalar x d n S hn D7 L i)),guard x d n S hn D7 L i a=1 := by
  letI : T2Space (Completion.Ambient d.disk) := S.completion.ambientT2
  apply eventually_nhdsSet_iff_forall.mpr
  intro a ha
  have hk := retained_compact x d n S L (thetaScalar x d n S hn D7 L i)
    (thetaScalar_compact x d n S hn D7 L i)
    ((thetaScalar_support x d n S hn D7 L i).trans (thetaCutoff x d n S hn D7 L).support)
  obtain ⟨p,hp,rfl⟩ := hk.tsupport_extend_zero_subset continuous_subtype_val ha
  have hθ := tsupport_comp_subset_preimage (thetaScalar x d n S hn D7 L i)
    (copy_isOpenEmbedding x d n S).continuous hp
  change copy x d n S p∈tsupport (thetaScalar x d n S hn D7 L i) at hθ
  have hnear := (theta_guard_one_nhds x d n S hn D7 L i).filter_mono (nhds_le_nhdsSet hθ)
  have hret := (copy_isOpenEmbedding x d n S).continuous.continuousAt.eventually hnear
  rw [← (capAttachmentOriginalPiece x d S.completion).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq p]
  change ∀ᶠ q in 𝓝 p,guard x d n S hn D7 L i q.val=1
  filter_upwards [hret] with q hq
  rw [guard,transport_at_retained]
  exact hq

theorem thetaScalar_nonnegative (i : Index x d n S hn D7) (y : ActualTwoCapAttachment x d S.completion) :
    0≤thetaScalar x d n S hn D7 L i y :=
  mul_nonneg (GG39bPhase.core_nonnegative _) (GG39bNativeWeights.scalar_nonnegative _ _ _)
theorem thetaGuard_range (i : Index x d n S hn D7) (y : ActualTwoCapAttachment x d S.completion) :
    thetaGuard x d n S hn D7 L i y∈Icc 0 1 := by
  constructor
  · exact mul_nonneg (GG39bPhase.coreGuard_range _).1 (GG39bNativeWeights.guard_nonnegative _ _ _)
  · exact mul_le_one₀ (GG39bPhase.coreGuard_range _).2 (GG39bNativeWeights.guard_nonnegative _ _ _)
      (GG39bNativeWeights.guard_le_one _ _ _)

theorem scalar_nonnegative (i : Index x d n S hn D7) (a : Completion.Ambient d.disk) :
    0≤scalar x d n S hn D7 L i a := by
  classical
  by_cases h : ∃ p : capAttachmentOriginalPiece x d S.completion,p.val=a
  · obtain ⟨p,rfl⟩ := h
    rw [scalar,transport_at_retained]
    exact thetaScalar_nonnegative x d n S hn D7 L i _
  · rw [scalar,transport,Function.extend_apply' _ _ a h]
    exact le_refl 0

theorem guard_range (i : Index x d n S hn D7) (a : Completion.Ambient d.disk) :
    guard x d n S hn D7 L i a∈Icc 0 1 := by
  classical
  by_cases h : ∃ p : capAttachmentOriginalPiece x d S.completion,p.val=a
  · obtain ⟨p,rfl⟩ := h
    rw [guard,transport_at_retained]
    exact thetaGuard_range x d n S hn D7 L i _
  · rw [guard,transport,Function.extend_apply' _ _ a h]
    norm_num

#print axioms thetaScalar_native_smooth
#print axioms scalar_native_readback
#print axioms core_square_sum
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalPartition
