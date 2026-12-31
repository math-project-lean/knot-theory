import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.AdjointNativeGraph

noncomputable section

open Set Function
open scoped Topology
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndCoreRecodingPreservesItsClosedGaugeGraph

universe u

open private completionEquiv from KnotHolonomy.ProofExecution20261113.AdjointNativeGraph

/-- A distance-preserving recoding of the core extends to the literal closures of its jet images. -/
private theorem extend_jet_recoding {C B C' B' : Type*} [MetricSpace B] [CompleteSpace B]
    [MetricSpace B'] [CompleteSpace B'] (oldJet : C → B) (newJet : C' → B') (F : C → C')
    (hDist : ∀ a b, dist (newJet (F a)) (newJet (F b)) = dist (oldJet a) (oldJet b)) :
    ∃ M : ↥(closure (range oldJet)) → ↥(closure (range newJet)), Isometry M ∧
      ∀ a : C, (M ⟨oldJet a, subset_closure (mem_range_self a)⟩).val = newJet (F a) := by
  let _ : PseudoMetricSpace C := PseudoMetricSpace.induced oldJet inferInstance
  let _ : IsClosed (closure (range newJet)) := isClosed_closure
  have hOld : Isometry oldJet := Isometry.of_dist_eq (fun _ _ => rfl)
  let toNew (a : C) : ↥(closure (range newJet)) :=
    ⟨newJet (F a), subset_closure (mem_range_self (F a))⟩
  have hNew : Isometry toNew := Isometry.of_dist_eq hDist
  let e := completionEquiv oldJet hOld
  let ext := UniformSpace.Completion.extension toNew
  refine ⟨ext ∘ e.symm, hNew.completion_extension.comp e.symm.isometry, ?_⟩
  intro a
  have he : e (a : UniformSpace.Completion C) = ⟨oldJet a, subset_closure (mem_range_self a)⟩ :=
    Subtype.ext (UniformSpace.Completion.extension_coe hOld.uniformContinuous a)
  change (UniformSpace.Completion.extension toNew (e.symm _)).val = newJet (F a)
  rw [← he, IsometryEquiv.symm_apply_apply, UniformSpace.Completion.extension_coe hNew.uniformContinuous]

/-- The same physical gauge is carried along the isometry of its stored positive jets. -/
theorem the_same_end_core_recoding_preserves_the_literal_closed_gauge_graph :
    ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega) (H : ASDWeightedGauge.EndGeometry S.bundle)
      (D : ASDWeightedGauge.NativeEndConnection S.bundle H S.reference.val.val),
    let R : ASDSetup.Raw.{u} d ν omega := { S with endGeometry := H, nativeEnd := D }
    let Core (T : ASDSetup.Raw.{u} d ν omega) :=
      ASDWeightedGauge.SmoothCore T.bundle T.endGeometry T.atlas T.metricData.metric
        T.measure T.reference.val.val T.nativeEnd T.order
    let positiveJetMap (T : ASDSetup.Raw.{u} d ν omega) :=
      ASDWeightedGauge.positiveJetMap T.bundle T.endGeometry T.atlas T.metricData.metric
        T.measure T.reference.val.val T.nativeEnd T.order
    let coreGraphMap (T : ASDSetup.Raw.{u} d ν omega) :=
      ASDWeightedGauge.coreGraphMap T.bundle T.endGeometry T.atlas T.metricData.metric
        T.measure T.reference.val.val T.nativeEnd T.order
    ∀ (F : Core S → Core R),
      (∀ c, (F c).val = c.val) →
      (∀ (j : Fin S.order) c e,
        dist ((positiveJetMap R (F c)).ofLp j) ((positiveJetMap R (F e)).ofLp j) =
          dist ((positiveJetMap S c).ofLp j) ((positiveJetMap S e).ofLp j)) →
      ∃ M : ↥(closure (range (positiveJetMap S))) → ↥(closure (range (positiveJetMap R))),
        Isometry M ∧
        ∃ L : S.Gauge → R.Gauge,
          Continuous L ∧
          (∀ u, (L u).val.1 = u.val.1) ∧
          (∀ u, ∃ h : u.val.2 ∈ closure (range (positiveJetMap S)),
            (L u).val.2 = (M ⟨u.val.2, h⟩).val) ∧
          ∀ c : Core S,
            (L ⟨coreGraphMap S c, subset_closure (Set.mem_range_self c)⟩).val =
              coreGraphMap R (F c) := by
  intro K d ν omega S H D R Core positiveJetMap coreGraphMap F hSame hDist
  have hJetDist (c e : Core S) :
      dist (positiveJetMap R (F c)) (positiveJetMap R (F e)) =
        dist (positiveJetMap S c) (positiveJetMap S e) := by
    rw [dist_eq_norm, dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [PiLp.sub_apply, ← dist_eq_norm] using
      congrArg (fun x : ℝ => x ^ 2) (hDist j c e)
  obtain ⟨M, hM, hMCore⟩ := extend_jet_recoding (positiveJetMap S) (positiveJetMap R) F hJetDist

  have hProject : MapsTo Prod.snd (range (coreGraphMap S)) (range (positiveJetMap S)) := by
    rintro _ ⟨c, rfl⟩
    exact mem_range_self c
  have hSecond (u : S.Gauge) : u.val.2 ∈ closure (range (positiveJetMap S)) :=
    hProject.closure continuous_snd u.property
  let oldSecond (u : S.Gauge) : ↥(closure (range (positiveJetMap S))) := ⟨u.val.2, hSecond u⟩
  have hOldSecond : Continuous oldSecond :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  let intoOld (c : Core S) : S.Gauge := ⟨coreGraphMap S c, subset_closure (mem_range_self c)⟩
  have hDense : DenseRange intoOld :=
    ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
      rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

  let raw (u : S.Gauge) :
      ASDWeightedGauge.ContinuousGauge S.bundle × ASDWeightedGauge.PositiveJetSpace S.measure S.order :=
    (u.val.1, (M (oldSecond u)).val)
  have hRaw : Continuous raw :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_subtype_val.comp (hM.continuous.comp hOldSecond))
  have hRawCore (c : Core S) : raw (intoOld c) = coreGraphMap R (F c) := by
    apply Prod.ext
    · exact congrArg (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle) (hSame c).symm
    · exact hMCore c
  let target := ASDWeightedGauge.GaugeJetSet R.bundle R.endGeometry R.atlas R.metricData.metric
    R.measure R.reference.val.val R.nativeEnd R.order
  have hMem : ∀ u : S.Gauge, raw u ∈ target :=
    isClosed_property hDense
      (show IsClosed {u : S.Gauge | raw u ∈ target} from isClosed_closure.preimage hRaw)
      (fun c => by
        rw [hRawCore c]
        exact subset_closure (mem_range_self (F c)))
  let L (u : S.Gauge) : R.Gauge := ⟨raw u, hMem u⟩
  exact ⟨M, hM, L, hRaw.subtype_mk _, fun _ => rfl, fun u => ⟨hSecond u, rfl⟩, hRawCore⟩

#print axioms the_same_end_core_recoding_preserves_the_literal_closed_gauge_graph

end KnotHolonomy.ProofExecution20261113.OriginalASDEndCoreRecodingPreservesItsClosedGaugeGraph
