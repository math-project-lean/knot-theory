import KnotHolonomy.ProofExecution20261113.OriginalASDEndCoreRecodingPreservesItsClosedGaugeGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDEndReselectionPreservesWeightedTensorDistances
import KnotHolonomy.ProofExecution20261113.OriginalASDAdjointCoreRecodingPreservesPhysicalRealization
import KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout

noncomputable section

open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113

open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric.PhysicalTangent

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndRecodingPreservesItsPhysicalWeakGaugeJets

universe u

open private ae_equal_distances_at_limits from
  KnotHolonomy.ProofExecution20261113.OriginalASDAdjointCoreRecodingPreservesPhysicalRealization

private def endRead {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ {p : ℕ}, CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber S.bundle) p →
      ASDGeometry.Complement S.completion →
      EuclideanSpace ℝ ((Fin p → Fin 4) × Fin ASDWeightedGauge.endCoefficientDimension) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.endGeometry.fiberBundle
  letI := S.endGeometry.vectorBundle
  letI := S.endGeometry.smoothBundle
  intro p T
  exact CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel S.metricData.metric
    ASDWeightedGauge.endCoefficientBasis (fun _ => 1) T

private theorem positive_core_slot_reads_its_smooth_jet
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    ∀ (c : ASDWeightedGauge.SmoothCore S.bundle S.endGeometry S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeEnd S.order) (j : Fin S.order),
      (fun q => ((ASDWeightedGauge.positiveJetMap S.bundle S.endGeometry S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order c).ofLp j) q)
        =ᵐ[S.measure]
      endRead S (EndHigherCovariantJets.smoothEndJetTensor S.bundle S.endGeometry
        S.metricData.metric S.reference.val.val S.nativeEnd
        (ASDWeightedGauge.gaugeTensor S.bundle (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle c.val))
        c.property.2.1 (j.val + 1)) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.endGeometry.fiberBundle
  letI := S.endGeometry.vectorBundle
  letI := S.endGeometry.smoothBundle
  letI : MeasurableSpace P := borel P
  intro c j
  refine (c.property.2.2 j).coeFn_toLp.trans (Eventually.of_forall ?_)
  intro q
  unfold endRead CovariantSobolev.weightedJet CovariantWeakSobolev.weightedTensor
  rw [EndHigherCovariantJets.smoothEndJetTensor_full_value S.bundle S.endGeometry
    S.metricData.metric S.reference.val.val S.nativeEnd
    (ASDWeightedGauge.gaugeTensor S.bundle (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle c.val))
    c.property.2.1 (j.val + 1) q]

private theorem pointwise_endRead_injective
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ {p : ℕ} (T U : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber S.bundle) p)
      (q : P), endRead S T q = endRead S U q → T q = U q := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.endGeometry.fiberBundle
  letI := S.endGeometry.vectorBundle
  letI := S.endGeometry.smoothBundle
  intro p T U q h
  let g := S.metricData.metric
  let B : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q) :=
    (originalMetricONB g q).toBasis.map (toNative g q)
  have hB (i : Fin 4) : B i = CovariantSobolev.metricFrame g q i := by
    simp [B, originalMetricONB_full_value]
  let f := originalFiberIsometry (V := ASDWeightedGauge.EndFiber S.bundle)
    ASDWeightedGauge.EndModel q ASDWeightedGauge.endCoefficientBasis
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin p => B)
  intro a
  apply f.injective
  ext i
  have hi := congrArg
    (fun z : EuclideanSpace ℝ ((Fin p → Fin 4) × Fin ASDWeightedGauge.endCoefficientDimension) =>
      z (a, i)) h
  simpa [endRead, CovariantWeakSobolev.weightedTensor, f, originalFiberIsometry, hB] using hi

/-- Completing an end-core recoding with identical physical jets preserves the
physical tensor of each weak gauge slot. -/
theorem the_same_end_core_recoding_preserves_the_literal_physical_weak_gauge_jets :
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
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    ∀ (F : Core S → Core R),
      (∀ c, (F c).val = c.val) →
      (∀ (j : Fin S.order) c e,
        dist ((positiveJetMap R (F c)).ofLp j) ((positiveJetMap R (F e)).ofLp j) =
          dist ((positiveJetMap S c).ofLp j) ((positiveJetMap S e).ofLp j)) →
      (∀ (c : Core S) (j : Fin S.order),
        EndHigherCovariantJets.smoothEndJetTensor R.bundle R.endGeometry R.metricData.metric
          R.reference.val.val R.nativeEnd
          (ASDWeightedGauge.gaugeTensor R.bundle (ASDWeightedGauge.ContinuousGauge.ofSmooth R.bundle (F c).val))
          (F c).property.2.1 (j.val + 1) =
        EndHigherCovariantJets.smoothEndJetTensor S.bundle S.endGeometry S.metricData.metric
          S.reference.val.val S.nativeEnd
          (ASDWeightedGauge.gaugeTensor S.bundle (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle c.val))
          c.property.2.1 (j.val + 1)) →
      ∃ L : S.Gauge → R.Gauge,
        Continuous L ∧
        (∀ u, (L u).val.1 = u.val.1) ∧
        ∀ (u : S.Gauge) (T₀ T₁ : ASDWeightedGauge.WeakJets S.bundle S.order),
          ASDWeightedGauge.WeakJetRealization S.bundle S.endGeometry S.metricData.metric
            S.measure S.reference.val.val S.nativeEnd S.order u.val.1 u.val.2 T₀ →
          ASDWeightedGauge.WeakJetRealization R.bundle R.endGeometry R.metricData.metric
            R.measure R.reference.val.val R.nativeEnd R.order (L u).val.1 (L u).val.2 T₁ →
          ∀ j : Fin (S.order + 1), ∀ᵐ q ∂S.measure, T₀ j q = T₁ j q := by
  intro K d ν omega S H D R Core positiveJetMap coreGraphMap G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro F hSame hDist hPhysicalJet
  obtain ⟨M, hM, L, hContinuous, hSameGauge, hSecond, hGraphCore⟩ :=
    OriginalASDEndCoreRecodingPreservesItsClosedGaugeGraph.the_same_end_core_recoding_preserves_the_literal_closed_gauge_graph
      S H D F hSame hDist
  refine ⟨L, hContinuous, hSameGauge, ?_⟩
  intro u T₀ T₁ hOld hNew j
  refine Fin.cases (motive := fun j => ∀ᵐ q ∂S.measure, T₀ j q = T₁ j q) ?_ ?_ j
  · have hZero := hOld.1.trans
      ((congrArg (ASDWeightedGauge.gaugeTensor S.bundle) (hSameGauge u)).symm.trans hNew.1.symm)
    exact Eventually.of_forall fun q => congrFun hZero q
  · intro i
    let μ := S.measure
    let intoOld (c : Core S) : ↥(closure (range (positiveJetMap S))) :=
      ⟨positiveJetMap S c, subset_closure (mem_range_self c)⟩
    have hMCore (c : Core S) : (M (intoOld c)).val = positiveJetMap R (F c) := by
      let v : S.Gauge :=
        ⟨coreGraphMap S c, subset_closure (mem_range_self c)⟩
      obtain ⟨hv, hStored⟩ := hSecond v
      have hActual : (L v).val.2 = positiveJetMap R (F c) :=
        congrArg Prod.snd (hGraphCore c)
      exact hStored.symm.trans hActual
    obtain ⟨hu, hStored⟩ := hSecond u
    obtain ⟨s, hs, hLimit⟩ := mem_closure_iff_seq_limit.mp hu
    choose c hc using hs
    have hOldLimit : Tendsto (fun n => positiveJetMap S (c n)) atTop (𝓝 u.val.2) :=
      hLimit.congr (fun n => (hc n).symm)
    have hOldClosure : Tendsto (fun n => intoOld (c n)) atTop (𝓝 (⟨u.val.2, hu⟩ :
        ↥(closure (range (positiveJetMap S))))) :=
      tendsto_subtype_rng.mpr hOldLimit
    have hNewLimit : Tendsto (fun n => positiveJetMap R (F (c n))) atTop
        (𝓝 (L u).val.2) := by
      rw [hStored]
      exact (((continuous_subtype_val.comp hM.continuous).tendsto _).comp hOldClosure).congr
        (fun n => hMCore (c n))

    let Slot (l : Fin S.order) := Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDWeightedGauge.endCoefficientDimension) 0 (l.val + 1)) 2 μ
    let projection : ASDWeightedGauge.PositiveJetSpace μ S.order →L[ℝ] Slot i :=
      PiLp.proj 2 _ i
    have hOldSlot : Tendsto (fun n => (positiveJetMap S (c n)).ofLp i) atTop
        (𝓝 (u.val.2.ofLp i)) := (projection.continuous.tendsto _).comp hOldLimit
    have hNewSlot : Tendsto (fun n => (positiveJetMap R (F (c n))).ofLp i) atTop
        (𝓝 ((L u).val.2.ofLp i)) := (projection.continuous.tendsto _).comp hNewLimit

    let smooth (e : Core S) :=
      EndHigherCovariantJets.smoothEndJetTensor S.bundle S.endGeometry S.metricData.metric
        S.reference.val.val S.nativeEnd
        (ASDWeightedGauge.gaugeTensor S.bundle (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle e.val))
        e.property.2.1 (i.val + 1)
    have hDistance (n : ℕ) : ∀ᵐ q ∂μ,
        dist (endRead S (T₀ i.succ) q) (((positiveJetMap S (c n)).ofLp i) q) =
          dist (endRead R (T₀ i.succ) q) (((positiveJetMap R (F (c n))).ofLp i) q) := by
      have hNewCore : (fun q => ((positiveJetMap R (F (c n))).ofLp i) q)
          =ᵐ[μ] endRead R (smooth (c n)) := by
        have h := positive_core_slot_reads_its_smooth_jet R (F (c n)) i
        rw [hPhysicalJet (c n) i] at h
        exact h
      filter_upwards [positive_core_slot_reads_its_smooth_jet S (c n) i, hNewCore] with q h₀ h₁
      rw [h₀, h₁]
      exact (OriginalASDEndReselectionPreservesWeightedTensorDistances.the_same_physical_weighted_end_tensor_keeps_its_pointwise_and_lp_distances
        S.bundle S.endGeometry H S.metricData.metric μ
        (CovariantSobolev.tensorRank 0 (i.val + 1)) (fun _ => 1) (T₀ i.succ) (smooth (c n))).2.1 q

    have hAtLimit : ∀ᵐ q ∂μ,
        dist (endRead S (T₀ i.succ) q) ((u.val.2.ofLp i) q) =
          dist (endRead R (T₀ i.succ) q) (((L u).val.2.ofLp i) q) := by
      exact ae_equal_distances_at_limits (fun _ => 1) _ _ hOldSlot hNewSlot
        (fun n => by simpa only [one_smul] using hDistance n) |>.mono
        (fun _ h => by simpa only [one_smul] using h)
    filter_upwards [hAtLimit, hOld.2.2 i, hNew.2.2 i] with q hLimits hOldRead hNewRead
    have h₀ : endRead S (T₀ i.succ) q = (u.val.2.ofLp i) q := hOldRead
    have h₁ : endRead R (T₁ i.succ) q = ((L u).val.2.ofLp i) q := hNewRead
    rw [h₀, ← h₁, dist_self] at hLimits
    exact pointwise_endRead_injective R (T₀ i.succ) (T₁ i.succ) q
      (dist_eq_zero.mp hLimits.symm)

#print axioms the_same_end_core_recoding_preserves_the_literal_physical_weak_gauge_jets

end KnotHolonomy.ProofExecution20261113.OriginalASDEndRecodingPreservesItsPhysicalWeakGaugeJets
