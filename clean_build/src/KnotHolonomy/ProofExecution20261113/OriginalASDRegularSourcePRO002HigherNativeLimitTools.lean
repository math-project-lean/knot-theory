import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisTensorDescent
import KnotHolonomy.ProofExecution20261113.OriginalASDAllOrderCompactCoverApproximationsReturnTheSameClosedScalarJet

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold ENNReal BigOperators
open private same_cauchy_limit_from_ordered_reads product_norm_le_card_mul from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllOrderCompactCoverApproximationsReturnTheSameClosedScalarJet
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 100000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeLimitTools
universe u v

/-- The actual chosen cover descent preserves subtraction for the same
deck-equivariant full tensors, at every rank. -/
theorem same_actual_full_tensor_descent_preserves_subtraction
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (p : ℕ)
      (theta eta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
        ASDAdjoint.AdjointModel),
      (∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
        theta (ASDAdjoint.deckCoordinates ν j z)
          (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
            (S.atlas.charts s).isotropy j (theta z v)) →
      (∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
        eta (ASDAdjoint.deckCoordinates ν j z)
          (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
            (S.atlas.charts s).isotropy j (eta z v)) →
      actualOriginalCoverTensorDescend S hGeom s p (theta - eta) =
        actualOriginalCoverTensorDescend S hGeom s p theta -
          actualOriginalCoverTensorDescend S hGeom s p eta := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s p theta eta hTheta hEta
  have hSub : ∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
      (theta - eta) (ASDAdjoint.deckCoordinates ν j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
          (S.atlas.charts s).isotropy j ((theta - eta) z v) := by
    intro j z v
    change theta _ _ - eta _ _ = (S.atlas.charts s).isotropy j (theta z v - eta z v)
    rw [hTheta,hEta,map_sub]
  funext q
  by_cases hq : ∃ z : ASDAdjoint.OffAxisSource (G := S.completion) ν
      (S.atlas.charts s).chart,
      ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z = q
  · obtain ⟨z,rfl⟩ := hq
    change actualOriginalCoverTensorDescend S hGeom s p (theta - eta) _ =
      actualOriginalCoverTensorDescend S hGeom s p theta _ -
        actualOriginalCoverTensorDescend S hGeom s p eta _
    rw [actual_original_cover_tensor_descend_at_cover S hGeom s p (theta - eta) hSub,
      actual_original_cover_tensor_descend_at_cover S hGeom s p theta hTheta,
      actual_original_cover_tensor_descend_at_cover S hGeom s p eta hEta]
    ext v
    simp [actualOriginalCoverTensorReturnAt]
  · change actualOriginalCoverTensorDescend S hGeom s p (theta - eta) q =
      actualOriginalCoverTensorDescend S hGeom s p theta q -
        actualOriginalCoverTensorDescend S hGeom s p eta q
    rw [actual_original_cover_tensor_descend_zero_off_image S hGeom s p (theta - eta) q hq,
      actual_original_cover_tensor_descend_zero_off_image S hGeom s p theta q hq,
      actual_original_cover_tensor_descend_zero_off_image S hGeom s p eta q hq,sub_self]

/-- A bound on the literal weighted native slots controls the actual original
finite-product jet norm. The product and its Lp representatives are unchanged. -/
theorem same_original_core_jet_norm_of_literal_slot_bounds
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (p k : ℕ)
      (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k)
      (M : ENNReal) (c : ℝ), M ≠ ⊤ → 0 ≤ c →
      (∀ j : Fin (k+1),
        eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val j.val)
          2 S.measure ≤ M * ENNReal.ofReal c) →
      ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k a‖ ≤
        ((k+1 : ℕ) : ℝ) * (M.toReal * c) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro p k a M c hM hc hBound
  let x := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p k a
  have hSlot (j : Fin (k+1)) : ‖x.ofLp j‖ ≤ M.toReal * c := by
    change ‖(a.val.property.2 j).toLp _‖ ≤ _
    rw [Lp.norm_toLp]
    have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top) (hBound j)
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] using hReal
  simpa only [Fintype.card_fin] using product_norm_le_card_mul x (M.toReal * c) hSlot

/-- Coordinate Cauchy control places the limit in the closure of the range of
the same original jetMap, at every tensor rank and order. -/
theorem same_original_core_cauchy_limit_belongs_to_its_native_sobolev_closure
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (p k : ℕ)
      (a : ℕ → ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k),
      let embed := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k
      ∀ (F : Type v) [NormedAddCommGroup F] (D : ℝ)
        (y : List (Fin 4) → ℕ → F) (v : List (Fin 4) → F),
        (∀ w, w.length ≤ k → Tendsto (y w) atTop (𝓝 (v w))) →
        (∀ n, ‖embed (a n)‖ ≤ D * ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4,
          ‖y (List.ofFn i) n‖) →
        (∀ n m, ‖embed (a n) - embed (a m)‖ ≤
          D * ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4,
            ‖y (List.ofFn i) n - y (List.ofFn i) m‖) →
        ∃ x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k,
          Tendsto (fun n => ASDDomains.ofCore S.bundle S.adjoint S.atlas
            S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k (a n))
            atTop (𝓝 x) ∧
          ‖(x : ASDDomains.JetSpace S.measure p k)‖ ≤
            D * ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖v (List.ofFn i)‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro p k a embed F _ D y v hLim hBound hDiff
  obtain ⟨x,hx,hNorm⟩ := same_cauchy_limit_from_ordered_reads k D (fun n => embed (a n))
    y v hLim hBound hDiff
  have hNative : x ∈ ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k := by
    exact isClosed_closure.mem_of_tendsto hx
      (Filter.Eventually.of_forall fun n => subset_closure ⟨a n,rfl⟩)
  exact ⟨⟨x,hNative⟩,tendsto_subtype_rng.mpr hx,hNorm⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeLimitTools
