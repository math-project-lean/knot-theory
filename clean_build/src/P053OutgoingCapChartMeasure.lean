import P053NativeChartMeasure
import P053LiftedChartMeasure
import P037OutgoingAuxiliaryMetric
import GG40ActualOutgoingSignedNativeMeasure

/-! Every genuine outgoing cap chart carries the SAME original native
volume, including its ramification divisor. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000
set_option maxRecDepth 4096
open Set Function Topology MeasureTheory Manifold
open scoped Topology ENNReal Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CapChartMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceOpenCollarGluing SourceCapMetricBoundaryCoverage SourceInteriorEuclideanCharts
open SourcePositiveMetricGram
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG41Original Geometry.GG41OutgoingPhysicalMeasure
open Geometry.GG41CollarMeasure GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OutgoingAtlas
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local notation "U" => nativeAuxCapInterior x d n
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
local instance : MeasurableSpace (originalFullBoundary x d n) := borel _
local instance : BorelSpace (originalFullBoundary x d n) := ⟨rfl⟩
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩

def outgoingInteriorMeasure : Measure U :=
  Measure.comap (Subtype.val : U → CapFilledCarrier x d n) B.sigma

theorem outgoing_interior_posted_measure :
    (actualGG40NativeSeamMeasure x d n hn S anchor B).restrict
      (range (leftInclusion (outgoingActualNativeOverlap x d n hn))) =
      Measure.map (leftInclusion (outgoingActualNativeOverlap x d n hn))
        (outgoingInteriorMeasure x d n hn S anchor B) := by
  classical
  let c := actualOutgoingNativeClosedCoreMap x d n hn
  let tc := actualOutgoingNativeClosedTailMap x d n hn
  let L := leftInclusion (outgoingActualNativeOverlap x d n hn)
  let j : U → CapFilledCarrier x d n := Subtype.val
  have hL : c ∘ j = L := by
    funext a
    change actualOutgoingNativeClosedCoreMap x d n hn a.val = _
    unfold actualOutgoingNativeClosedCoreMap
    rw [dif_pos a.property]
  have hci := (actualOutgoingNativeClosedCoreMap_isClosedEmbedding x d n hn)
  have ht := (actualOutgoingNativeClosedTailMap_isClosedEmbedding x d n hn)
  have hj : MeasurableEmbedding (Subtype.val : U → CapFilledCarrier x d n) :=
    MeasurableEmbedding.subtype_coe (nativeAuxCapInterior x d n).isOpen.measurableSet
  have hm := (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).isOpen_range.measurableSet
  have hpreC : c ⁻¹' range L = (U : Set (CapFilledCarrier x d n)) := by
    ext a
    constructor
    · rintro ⟨p,hp⟩
      have he : c p.val = c a := (congrFun hL p).trans hp
      exact hci.injective he ▸ p.property
    · intro ha
      exact ⟨⟨a,ha⟩,(congrFun hL ⟨a,ha⟩).symm⟩
  have hpreT : tc ⁻¹' range L = ∅ := by
    ext q
    constructor
    · rintro ⟨a,ha⟩
      let p : originalFullBoundary x d n × gg40SignedTailTime B.gamma :=
        (q.1,⟨q.2.val,(neg_lt_zero.mpr B.gamma_pos).trans_le q.2.property⟩)
      have hnneg := actualGG40SignedTailPosting_overlap_negative x d n hn S anchor B p a ha
      exact (not_lt_of_ge q.2.property hnneg).elim
    · exact False.elim
  have hmap : Measure.map j (outgoingInteriorMeasure x d n hn S anchor B) =
      B.sigma.restrict (U : Set (CapFilledCarrier x d n)) := by
    change Measure.map j (Measure.comap j B.sigma) = _
    have hrange : range (Subtype.val : U → CapFilledCarrier x d n) =
        (U : Set (CapFilledCarrier x d n)) := by
      ext a
      exact ⟨fun ⟨q,hq⟩ => hq ▸ q.property,fun ha => ⟨⟨a,ha⟩,rfl⟩⟩
    exact (hj.map_comap B.sigma).trans (congrArg (Measure.restrict B.sigma) hrange)
  change (Measure.map c B.sigma + Measure.map tc _).restrict _ = _
  rw [Measure.restrict_add,Measure.restrict_map hci.isEmbedding.continuous.measurable hm,
    Measure.restrict_map ht.isEmbedding.continuous.measurable hm,hpreC,hpreT,
    Measure.restrict_empty,Measure.map_zero,add_zero,←hmap,
    Measure.map_map hci.isEmbedding.continuous.measurable hj.measurable,hL]

theorem outgoing_cap_parameter_tensor (p : U) (z : E4)
    (hz : z ∈ (capChart x d n hn p).target) :
    actualCornerParameterTensor K B.g
      ((Subtype.val : U → CapFilledCarrier x d n) ∘ (capChart x d n hn p).symm) z =
      (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS).tensor (Sum.inl p) z := by
  let e := capChart x d n hn p
  have hd := mfderiv_comp z
    (((contMDiff_subtype_val (I := K) («U» := U) (n := ∞)) (e.symm z)).mdifferentiableAt (by simp))
    (e.symm.mdifferentiableAt (by simp) hz)
  rw [GC01.openSubtype_mfderiv_identity] at hd
  change mfderiv (𝓡 4) K ((Subtype.val : U → CapFilledCarrier x d n) ∘ e.symm) z =
    mfderiv (𝓡 4) K e.symm z at hd
  ext v w
  change B.g (e.symm z).val
    (mfderiv (𝓡 4) K ((Subtype.val : U → CapFilledCarrier x d n) ∘ e.symm) z v)
    (mfderiv (𝓡 4) K ((Subtype.val : U → CapFilledCarrier x d n) ∘ e.symm) z w) =
    B.g (e.symm z).val (mfderiv (𝓡 4) K e.symm z v) (mfderiv (𝓡 4) K e.symm z w)
  rw [hd] <;> rfl

theorem outgoing_cap_inverse_measure (p : U) :
    Measure.map (capChart x d n hn p).symm
      (((volume : Measure E4).withDensity
        (fun z => ENNReal.ofReal (NativeChartWeakJets.nativeMetricDensity
          (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS) (Sum.inl p) z))).restrict
            (capChart x d n hn p).target) =
      (outgoingInteriorMeasure x d n hn S anchor B).restrict (capChart x d n hn p).source := by
  let e := capChart x d n hn p
  let f : E4 → CapFilledCarrier x d n := (Subtype.val : U → CapFilledCarrier x d n) ∘ e.symm
  apply P053.NativeChartMeasure.map_inverse_of_image e.toOpenPartialHomeomorph
  intro Q hQ hsub
  rw [withDensity_apply _ hQ]
  have hj : MeasurableEmbedding (Subtype.val : U → CapFilledCarrier x d n) :=
    MeasurableEmbedding.subtype_coe (nativeAuxCapInterior x d n).isOpen.measurableSet
  change (Measure.comap (Subtype.val : U → CapFilledCarrier x d n) B.sigma) (e.symm '' Q) = _
  rw [hj.comap_apply,Set.image_image]
  have hsource : ∀ z ∈ Q, f z ∈ (euclideanChart K p.val).source := by
    intro z hz
    have hh := e.map_target (hsub hz)
    change (capChart x d n hn p).symm z ∈ (capChart x d n hn p).source at hh
    rw [capChart,P037OpenPartial.restrictDomain_source] at hh
    exact hh
  have hinj : InjOn f Q := by
    intro a ha b hb hab
    exact e.symm.injOn (hsub ha) (hsub hb) (Subtype.ext hab)
  have hf : ∀ z ∈ Q, ContMDiffAt (𝓡 4) K ∞ f z := by
    intro z hz
    exact (contMDiff_subtype_val (I := K) (n := ∞)).contMDiffAt.comp z
      (e.symm.contMDiffOn_toFun.contMDiffAt (e.symm.open_source.mem_nhds (hsub hz)))
  have hh := sameOutgoingMetricVolume_parameter_image x d n S hn anchor B p.val f Q hQ hsource hinj hf
  apply hh.trans
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hQ] with z hz
  rw [outgoing_cap_parameter_tensor x d n hn S anchor B hS p z (hsub hz)]
  rfl

theorem outgoing_cap_posted_measure (p : U) :
    Measure.map (P037OutgoingAtlas.charts x d n hn S anchor B (Sum.inl p)).symm
      (((volume : Measure E4).withDensity
        (fun z => ENNReal.ofReal (NativeChartWeakJets.nativeMetricDensity
          (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS) (Sum.inl p) z))).restrict
            (capChart x d n hn p).target) =
      (actualGG40NativeSeamMeasure x d n hn S anchor B).restrict
        (P037OutgoingAtlas.charts x d n hn S anchor B (Sum.inl p)).source :=
  P053.LiftedChartMeasure.map_inverse_lift (capChart x d n hn p).toOpenPartialHomeomorph
    (leftInclusion (outgoingActualNativeOverlap x d n hn))
    (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn))
    (outgoingInteriorMeasure x d n hn S anchor B)
    (actualGG40NativeSeamMeasure x d n hn S anchor B)
    ((volume : Measure E4).withDensity
      (fun z => ENNReal.ofReal (NativeChartWeakJets.nativeMetricDensity
        (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS) (Sum.inl p) z)))
    (outgoing_interior_posted_measure x d n hn S anchor B)
    (outgoing_cap_inverse_measure x d n hn S anchor B hS p)

theorem outgoing_cap_atlas_measure (p : U) :
    Measure.map ((P037OutgoingAtlas.nativeAtlas x d n hn S anchor B hS).projection (Sum.inl p))
      (((volume : Measure E4).restrict
        ((P037OutgoingAtlas.nativeAtlas x d n hn S anchor B hS).domain (Sum.inl p))).withDensity
          (fun z => ENNReal.ofReal (NativeChartWeakJets.nativeMetricDensity
            (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS) (Sum.inl p) z))) =
      (actualGG40NativeSeamMeasure x d n hn S anchor B).restrict
        (((P037OutgoingAtlas.nativeAtlas x d n hn S anchor B hS).projection (Sum.inl p)) ''
          ((P037OutgoingAtlas.nativeAtlas x d n hn S anchor B hS).domain (Sum.inl p))) := by
  let e := P037OutgoingAtlas.charts x d n hn S anchor B (Sum.inl p)
  change Measure.map e.symm (((volume : Measure E4).restrict e.target).withDensity
    (fun z => ENNReal.ofReal (NativeChartWeakJets.nativeMetricDensity
      (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS) (Sum.inl p) z))) =
    (actualGG40NativeSeamMeasure x d n hn S anchor B).restrict (e.symm '' e.target)
  rw [← restrict_withDensity e.open_target.measurableSet,e.symm_image_target_eq_source]
  exact outgoing_cap_posted_measure x d n hn S anchor B hS p

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CapChartMeasure
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CapChartMeasure.outgoing_cap_atlas_measure
